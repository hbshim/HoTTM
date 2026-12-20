;;; hottm-pg-build.el --- Guarded HoTTM builds in Proof General  -*- lexical-binding: t; -*-

(require 'cl-lib)
(require 'json)
(require 'subr-x)
(require 'hottm-pg)

(defvar-local hottm-pg--disk-version nil)
(defvar-local hottm-pg--flake-version nil)
(defvar hottm-pg--recovering nil)
(defvar proof-shell-before-process-hook)
(defvar proof-assert-command-hook)
(defvar proof-follow-mode)
(defvar coq-prog-name)
(defvar proof-script-buffer)
(defvar proof-shell-buffer)
(defvar proof-shell-busy)
(defvar proof-omit-proofs-option)
(defvar proof-shell-kill-function-also-kills-associated-buffers)
(defvar proof-shell-fiddle-frames)
(defvar proof-query-file-save-when-activating-scripting)
(declare-function span-at "span" (pt prop))
(declare-function span-property "span" (span name))
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-retract-until-point "proof-script" (&optional undo-action displayflags))
(declare-function proof-segment-up-to-parser "proof-script" (pos &optional next-command-end))
(declare-function proof-segment-up-to-using-cache "proof-script" (pos &rest args))
(declare-function proof-unprocessed-begin "proof-script" ())
(declare-function proof-shell-live-buffer "proof-shell" ())
(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function coq-goal-command-str-p "coq-syntax" (str))
(declare-function coq-save-command-p "coq-syntax" (span str))

(defun hottm-pg-compile-command ()
  "Build the visited HoTTM source through the checkout's guard."
  (format "make -C %s -j8 file %s"
          (shell-quote-argument hottm-pg--guarded-root)
          (shell-quote-argument
           (concat "HOTTM_FILE=" (file-relative-name (file-truename buffer-file-name)
                                                     hottm-pg--guarded-root)))))

(defun hottm-pg--disk-version (file)
  (when-let* ((attrs (file-attributes file)))
    (list (file-attribute-inode-number attrs) (file-attribute-size attrs)
          (file-attribute-modification-time attrs) (file-attribute-status-change-time attrs))))

(defun hottm-pg--remember-source ()
  (save-restriction
    (widen)
    (let ((file buffer-file-name)
          (version (hottm-pg--disk-version buffer-file-name))
          (hash (secure-hash 'sha256 (current-buffer))))
      (setq hottm-pg--disk-version
            (cons (and version (with-temp-buffer
                                 (insert-file-contents file)
                                 (equal hash (secure-hash 'sha256 (current-buffer))))
                       version)
                  hash)))))

(defun hottm-pg--flake-version ()
  (let ((default-directory hottm-pg--guarded-root))
    (mapcar (lambda (file)
              (with-temp-buffer
                (insert-file-contents-literally file)
                (cons (secure-hash 'sha256 (current-buffer))
                      (file-attribute-modification-time (file-attributes file)))))
            '("flake.nix" "flake.lock"))))

(defun hottm-pg--check-environment ()
  (let ((version (hottm-pg--flake-version)))
    (unless (equal (mapcar #'car version) (mapcar #'car hottm-pg--flake-version))
      (unless hottm-pg-environment-hook
        (user-error "HoTTM's flake changed. Reopen the script in its updated development shell"))
      ;; Some environment importers memoize by mtime. An unchanged timestamp
      ;; cannot authorize reuse of different flake contents.
      (when (and (memq 'my-coq-nix-env hottm-pg-environment-hook)
                 (equal (mapcar #'cdr version) (mapcar #'cdr hottm-pg--flake-version)))
        (user-error "Flake changed with preserved timestamps. Reopen in a freshly evaluated development shell"))
      (let ((default-directory (file-name-directory buffer-file-name)))
        (run-hooks 'hottm-pg-environment-hook))
      (setq hottm-pg--flake-version version))))

(defun hottm-pg--prepare-dependencies ()
  (hottm-pg--check-environment)
  (let ((default-directory hottm-pg--guarded-root)
        (file (file-truename buffer-file-name))
        (log (get-buffer-create "*HoTTM dependencies*")))
    (with-current-buffer log
      (let ((inhibit-read-only t)) (erase-buffer)))
    (unless (zerop (process-file "make" nil log nil "--no-print-directory" "-s" "-j8"
                                 "rocq-deps" (concat "HOTTM_FILE=" file)))
      (display-buffer log)
      (user-error "HoTTM dependency build failed. See %s" (buffer-name log)))
    (with-current-buffer log
      (goto-char (point-max))
      (unless (re-search-backward "^HOTTM_SESSION " nil t)
        (user-error "Missing HoTTM dependency record in %s" (buffer-name log)))
      (goto-char (match-end 0))
      (json-parse-buffer))))

(defun hottm-pg--launch-dependencies ()
  ;; A restart immediately following recovery already has this guarded result.
  (unless (file-exists-p buffer-file-name)
    (user-error "Save this new HoTTM script before starting its Dune toplevel"))
  (unless (and hottm-pg--recovering hottm-pg--prepared-session)
    (setq hottm-pg--prepared-session (hottm-pg--prepare-dependencies))))

(defun hottm-pg--session-changes (old new)
  "Return a reason to restart the current prover, or nil."
  (cond
   ((not old) "previous session has no build record")
   ((not (equal (gethash "context" old) (gethash "context" new))) "toolchain or build directory")
   ((not (equal (gethash "flags" old) (gethash "flags" new))) "Dune toplevel arguments")
   (t
    (let ((libraries (gethash "libraries" new))
          (plugins (gethash "plugins" new))
          (changed (make-hash-table :test #'equal))
          (elpi (not (equal (gethash "elpi" old) (gethash "elpi" new))))
          packages)
      (maphash (lambda (file hash)
                 (unless (equal hash (gethash file libraries))
                   (puthash (file-name-base file) t changed)))
               (gethash "libraries" old))
      (maphash (lambda (package hash)
                 (unless (equal hash (gethash package plugins)) (push package packages)))
               (gethash "plugins" old))
      (when (or packages elpi (> (hash-table-count changed) 0))
        (let ((session (hottm-pg--session)))
          (or (and (or packages elpi)
                   (let ((loaded (split-string (hottm-pg--query session "Print ML Modules"))))
                     (or (cl-intersection loaded packages :test #'equal)
                         (and elpi (cl-find-if (lambda (s) (string-match-p "elpi" s)) loaded)))))
              (and (> (hash-table-count changed) 0)
                   (cl-some
                    (lambda (lib)
                      (when (and (hottm-pg--name-p lib)
                                 (gethash (hottm-pg--leaf lib) changed))
                        (let ((reply (hottm-pg--query session (concat "Locate Library " lib))))
                          (if (string-match "\\bfile[ \t\n]+\\(.+\\.vo[sk]?\\)\\.?\\s-*\\'" reply)
                              (let* ((file (file-truename (match-string 1 reply)))
                                     (before (gethash file (gethash "libraries" old))))
                                (and (not (equal before (gethash file libraries))) lib))
                            lib))))
                    (split-string (hottm-pg--query session "Print Libraries")))))))))))

(defun hottm-pg--fresh-session-p (snapshot)
  (let ((default-directory hottm-pg--guarded-root)
        (output (generate-new-buffer " *HoTTM status*")))
    (unwind-protect
        (let ((status (process-file "python3" nil (list output t) nil
                                    "tools/live-build.py" "--editor-status")))
          (with-current-buffer output
            (unless (zerop status) (user-error "%s" (string-trim (buffer-string))))
            (equal (split-string (buffer-string))
                   (list (gethash "sources" snapshot) (gethash "products" snapshot)))))
      (kill-buffer output))))

(defun hottm-pg--incoming-source ()
  "Return changed disk text. Refuse an unreviewed merge before touching PG."
  (let ((version (hottm-pg--disk-version buffer-file-name)))
    (when (and (not version) (car hottm-pg--disk-version))
      (user-error "The visited source disappeared: %s" buffer-file-name))
    (unless (equal version (car hottm-pg--disk-version))
      (let* ((file buffer-file-name)
             (disk (with-temp-buffer (insert-file-contents file) (buffer-string)))
             (hash (secure-hash 'sha256 disk)))
        (unless (equal version (hottm-pg--disk-version file))
          (user-error "Source changed while reading %s. Retry" file))
        (cond ((or (equal hash (cdr hottm-pg--disk-version))
                   (equal hash (secure-hash 'sha256 (current-buffer))))
               (set-visited-file-modtime (nth 2 version))
               (setq hottm-pg--disk-version (cons version hash))
               nil)
              ((buffer-modified-p)
               (user-error "Unsaved edits and external changes in %s. Review with M-x diff-buffer-with-file" file))
              (t disk))))))

(defun hottm-pg--replay-positions (command limit)
  "Pair occurrences of COMMAND through LIMIT with their enclosing goal statement."
  (let (goal matches)
    ;; PG returns the last sentence first. Walk forwards to identify its goal.
    (dolist (seg (reverse (condition-case nil (proof-segment-up-to-parser limit) (error nil))))
      (when (and (consp seg) (eq (car seg) 'cmd))
        (let ((text (nth 1 seg)))
          (when (coq-goal-command-str-p text) (setq goal text))
          (when (equal text command) (push (cons (nth 2 seg) goal) matches))
          (when (coq-save-command-p nil text) (setq goal nil)))))
    matches))

(defun hottm-pg--refresh-source (disk)
  "Refresh a clean script and return a checked position for subsequent replay."
  (let* ((script (current-buffer))
         (end (proof-unprocessed-begin))
         (span (and (> end (point-min)) (span-at (1- end) 'type)))
         (command (and span (span-property span 'cmd)))
         (change (1+ (or (cl-mismatch disk (buffer-substring-no-properties (point-min) end))
                         (length disk)))))
    (when (< change end)
      (save-excursion (goto-char change) (proof-retract-until-point))
      (proof-shell-wait)
      (when (> (proof-unprocessed-begin) change)
        (user-error "Proof General could not retract the changed command")))
    (let* ((boundary (proof-unprocessed-begin))
           (anchor (and (< change end) (assq end (hottm-pg--replay-positions command end))))
           (version (hottm-pg--disk-version buffer-file-name)))
      (unless (and (not (buffer-modified-p)) (equal disk (hottm-pg--incoming-source))
                   (string-prefix-p (buffer-substring-no-properties (point-min) boundary) disk))
        (user-error "Source or processed prefix changed during refresh. Retry"))
      (if (fboundp 'my-coq-refresh-after-integration)
          (my-coq-refresh-after-integration)
        (with-temp-buffer
          (insert (substring disk (1- boundary)))
          (let ((tail (current-buffer)))
            (with-current-buffer script
              (let ((previous (visited-file-modtime)) accepted)
                (unwind-protect
                    (progn
                      (set-visited-file-modtime (nth 2 version))
                      (save-excursion
                        (save-restriction
                          (narrow-to-region boundary (point-max))
                          (let ((buffer-read-only nil))
                            (atomic-change-group (replace-buffer-contents tail)))))
                      (set-buffer-modified-p nil)
                      (setq accepted t))
                  (unless accepted (set-visited-file-modtime previous))))))))
      (setq hottm-pg--disk-version (cons version (secure-hash 'sha256 disk)))
      (unless (equal version (hottm-pg--disk-version buffer-file-name))
        (user-error "File changed again during refresh. Repeat the command"))
      ;; Never replay to an old character offset in rewritten mathematics.
      (if (>= change end) end
        (let ((matches (and anchor
                            (cl-remove-if-not
                             (lambda (entry) (equal (cdr entry) (cdr anchor)))
                             (hottm-pg--replay-positions command (point-max))))))
          (if (length= matches 1) (caar matches)
            (message "Previous proof or command changed or is ambiguous. Stopped at %d" boundary)
            boundary))))))

(defun hottm-pg--synchronize (&optional before-assert)
  "Check the visited source and the active prover at a PG command boundary."
  (unless hottm-pg--recovering
    (save-restriction
      (widen)
      (let* ((disk (hottm-pg--incoming-source))
             (active (and (eq (current-buffer) proof-script-buffer) (proof-shell-live-buffer)))
             (process (and active (get-buffer-process proof-shell-buffer)))
             (snapshot (and process (process-get process 'hottm-build)))
             (changed (and active (equal coq-prog-name hottm-pg--dune-top)
                           (or (not snapshot) (not (hottm-pg--fresh-session-p snapshot))))))
        (when (or disk changed)
          (when (and active proof-shell-busy)
            (user-error "HoTTM changed during proof processing. Continue at the next idle boundary"))
          (let* ((hottm-pg--recovering t)
                 (proof-follow-mode nil)
                 (proof-omit-proofs-option nil)
                 (proof-shell-kill-function-also-kills-associated-buffers nil)
                 (proof-shell-fiddle-frames nil)
                 (proof-query-file-save-when-activating-scripting nil)
                 (next (if changed (hottm-pg--prepare-dependencies) snapshot))
                 (reason (and changed (hottm-pg--session-changes snapshot next)))
                 (target (if disk (save-window-excursion (hottm-pg--refresh-source disk))
                           (proof-unprocessed-begin))))
            (when active
              (setq hottm-pg--prepared-session next)
              (save-window-excursion
                (save-excursion
                  (goto-char target)
                  (cond (reason (message "Restarting Rocq after change to %s" reason)
                                (hottm-pg-restart-and-replay t))
                        ((> target (proof-unprocessed-begin)) (proof-assert-until-point)))
                  (proof-shell-wait)))
              (process-put (get-buffer-process proof-shell-buffer) 'hottm-build next)
              (unless (= target (proof-unprocessed-begin))
                (user-error "Replay stopped at %d. See the Proof General response" (proof-unprocessed-begin))))
            (when (and before-assert disk)
              ;; PG segmented this group before invoking its assertion hook.
              (user-error "HoTTM source refreshed. Continue from the checked boundary"))))))))

(defun hottm-pg--guard-assert ()
  (hottm-pg--synchronize t)
  (when (and (not hottm-pg--recovering) (buffer-modified-p))
    ;; Dune discovered the dependencies of the saved script. An unsaved new
    ;; Require could otherwise load an old object left from another target.
    (let ((commands (proof-segment-up-to-using-cache (point))) end)
      (dolist (seg commands)
        (when (and (consp seg) (eq (car seg) 'cmd)
                   (string-match-p "\\_<\\(?:Require\\|Load\\|Declare ML Module\\|Extra Dependency\\)\\_>"
                                   (nth 1 seg)))
          (setq end (max (or end 0) (nth 2 seg)))))
      (when end
        (let ((file buffer-file-name)
              (prefix (save-restriction (widen) (buffer-substring-no-properties (point-min) end))))
          (unless (with-temp-buffer (insert-file-contents file) (string-prefix-p prefix (buffer-string)))
            (user-error "Save the changed import so Dune can prepare its dependencies, then continue")))))))

(defun hottm-pg-build-setup (root)
  "Install the guarded workflow only in a script owned by this HoTTM ROOT."
  (setq-local hottm-pg--guarded-root (file-truename root))
  (let ((script (current-buffer)))
    (setq-local compilation-save-buffers-predicate (lambda () (eq (current-buffer) script))))
  (when (equal compile-command '(hottm-pg--compile-command))
    (setq-local compile-command '(hottm-pg-compile-command)))
  (unless hottm-pg--disk-version (hottm-pg--remember-source))
  (setq hottm-pg--flake-version (hottm-pg--flake-version))
  (add-hook 'after-save-hook #'hottm-pg--remember-source nil t)
  (add-hook 'after-revert-hook #'hottm-pg--remember-source nil t)
  (add-function :before-while (local 'buffer-stale-function)
                (lambda (&optional unattended)
                  (or (not unattended)
                      (and (not (buffer-modified-p))
                           (not (eq (current-buffer) proof-script-buffer))
                           (= (proof-unprocessed-begin) (point-min))))))
  (auto-revert-mode 1)
  (add-hook 'hottm-pg-before-compile-hook #'hottm-pg--synchronize nil t)
  (add-hook 'hottm-pg-before-compile-hook #'hottm-pg--check-environment nil t)
  (when (equal coq-prog-name hottm-pg--dune-top)
    (add-hook 'proof-shell-before-process-hook #'hottm-pg--launch-dependencies -50 t)
    (add-hook 'proof-assert-command-hook #'hottm-pg--guard-assert -90 t))
  (setq-local hottm-pg-compilation-finish-function
              (lambda (_buffer _status)
                (when (and (buffer-live-p proof-script-buffer)
                           ;; A compile sentinel can run while PG is starting
                           ;; the new prover, before its build record is attached.
                           (or (not (buffer-live-p proof-shell-buffer))
                               (not (buffer-local-value 'hottm-pg--launch-buffer proof-shell-buffer)))
                           (equal (buffer-local-value 'hottm-pg--guarded-root proof-script-buffer)
                                  (file-truename root)))
                  (with-current-buffer proof-script-buffer
                    (unless proof-shell-busy
                      (condition-case err (hottm-pg--synchronize)
                        (error (message "%s" (error-message-string err))))))))))

(provide 'hottm-pg-build)
;;; hottm-pg-build.el ends here
