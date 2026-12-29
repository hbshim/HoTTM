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
(defvar coq-prog-args)
(defvar coq-load-path)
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

(defvar hottm-pg--status-serial 0)

(defun hottm-pg--status-context ()
  ;; A pipe inherits its environment once. Replacing Python or this script
  ;; (even with the same mtime) must retire that pipe as well.
  (let ((python (or (executable-find "python3") (user-error "Missing Python 3"))))
    (list (file-truename default-directory)
          python (file-truename python) (hottm-pg--disk-version (file-truename python))
          (hottm-pg--disk-version "tools/live-build.py")
          (copy-sequence exec-path) (copy-sequence process-environment))))

(defun hottm-pg--fresh-session-p (snapshot &optional prepare-on-busy)
  "Compare fresh stamps under the build lock. Never cache a positive answer."
  (let* ((default-directory hottm-pg--guarded-root)
         (name (concat "HoTTM status " default-directory))
         (context (hottm-pg--status-context))
         (proc (get-process name))
         (id (number-to-string (cl-incf hottm-pg--status-serial)))
         (deadline (+ (float-time) 3))
         reply)
    (when (and proc (not (process-get proc 'context)))
      (user-error "HoTTM status process name is already in use"))
    (when (and proc (process-get proc 'checking))
      (user-error "Another dependency check is in progress"))
    (unless (and (process-live-p proc) (equal context (process-get proc 'context)))
      (when proc (delete-process proc))
      (setq proc (make-process
                  :name name :command (list (nth 1 context) "-B" "-u" "tools/live-build.py"
                                            "--editor-server")
                  :connection-type 'pipe :coding 'utf-8-unix :noquery t
                  :sentinel #'ignore
                  :filter (lambda (p chunk)
                            (process-put p 'reply (concat (process-get p 'reply) chunk)))))
      (process-put proc 'context context))
    (process-put proc 'checking t)
    (unwind-protect
        (progn
          (when (process-get proc 'reply) (user-error "Unsolicited HoTTM status"))
          (process-send-string proc (concat id "\n"))
          (while (and (process-live-p proc) (< (float-time) deadline)
                      (not (string-search "\n" (or (process-get proc 'reply) ""))))
            (accept-process-output proc 0.05))
          (let ((line (process-get proc 'reply)))
            (unless (and (process-live-p proc) line
                         (equal context (hottm-pg--status-context))
                         (string-match-p
                          (concat "\\`" id " \\(?:busy\\|[0-9a-f]\\{64\\} [0-9a-f]\\{64\\}\\)\n\\'") line))
              (user-error "Missing, stale or invalid HoTTM status. Repeat the command"))
            (setq reply line)
            (process-put proc 'reply nil)))
      (process-put proc 'checking nil)
      ;; Drop partial reads on timeout, C-g or protocol errors. No retry here.
      (unless reply (delete-process proc)))
    (when (and (not prepare-on-busy) (equal reply (concat id " busy\n")))
      (user-error "HoTTM build in progress. Repeat at the next idle boundary"))
    (equal reply (concat id " " (gethash "sources" snapshot) " "
                         (gethash "products" snapshot) "\n"))))

(defvar proof-prepare-command-function)
(defvar proof-cancel-preparation)
(defvar proof-action-list)
(defvar hottm-pg--submission nil
  "Script and optional build record while resuming an interactive command.")

(defun hottm-pg--build-command ()
  (unless (file-regular-p buffer-file-name)
    (user-error "Save the script before starting its Dune toplevel"))
  (list "make" "--no-print-directory" "-s" "-j8" "rocq-deps"
        (concat "HOTTM_FILE=" (file-truename buffer-file-name))))

(defun hottm-pg--build-record (log)
  (with-current-buffer log
    (goto-char (point-max))
    (unless (re-search-backward "^HOTTM_SESSION " nil t)
      (user-error "Missing HoTTM dependency record in %s" (buffer-name log)))
    (let ((start (match-end 0)))
      (when (re-search-backward "^HOTTM_SESSION " nil t)
        (user-error "Ambiguous dependency record in %s" (buffer-name log)))
      (goto-char start)
      (json-parse-buffer))))

(defun hottm-pg--prepare-dependencies ()
  "Use the interactive result or prepare for a synchronous PG caller."
  (hottm-pg--check-environment)
  (let* ((default-directory hottm-pg--guarded-root)
         (session
          (if hottm-pg--submission
              (or (and (eq (car hottm-pg--submission) (current-buffer))
                       (cdr hottm-pg--submission))
                  (user-error "HoTTM changed before submission. Repeat the command"))
            (let ((log (get-buffer-create "*HoTTM dependencies*")))
              (with-current-buffer log (let ((inhibit-read-only t)) (erase-buffer)))
              (unless (zerop (apply #'process-file "make" nil log nil
                                    (cdr (hottm-pg--build-command))))
                (display-buffer log)
                (user-error "HoTTM dependency build failed. See %s" (buffer-name log)))
              (hottm-pg--build-record log)))))
    (unless (hottm-pg--fresh-session-p session)
      (user-error "Dependencies changed during preparation. Repeat the command"))
    session))

(defun hottm-pg--request-state ()
  "Capture the script, command boundary, shell, launch inputs and disk revision."
  (let* ((default-directory hottm-pg--guarded-root)
         (proc (and (proof-shell-live-buffer) (get-buffer-process proof-shell-buffer))))
    (list buffer-file-name (file-truename buffer-file-name)
          (hottm-pg--disk-version buffer-file-name) (buffer-chars-modified-tick)
          (point-min) (point-max) (proof-unprocessed-begin)
          proof-script-buffer proc (and proc (process-get proc 'hottm-build))
          (hottm-pg--status-context) (hottm-pg--flake-version)
          coq-prog-name (copy-tree coq-prog-args) (copy-tree coq-load-path))))

(defun hottm-pg--finish-preparation (build script window state cancel resume)
  "Resume one request only if it still owns the unchanged script and session."
  (let ((log (process-buffer build)))
    (unless (and (buffer-live-p script) (buffer-live-p log))
      (user-error "Preparation buffer closed. No command submitted"))
    (unless (and (eq (process-status build) 'exit) (zerop (process-exit-status build)))
      (user-error "Dependency build failed. See %s" (buffer-name log)))
    (with-current-buffer script
      (let* ((record (hottm-pg--build-record log))
             (hottm-pg--submission (cons script record)))
        ;; Waiting for the status reply may run timers and other sentinels.
        (unless (and (equal state (hottm-pg--request-state))
                     (hottm-pg--fresh-session-p record)
                     (eq proof-cancel-preparation cancel)
                     (eq window (selected-window))
                     (eq script (window-buffer window))
                     (not proof-shell-busy) (not proof-action-list)
                     (equal state (hottm-pg--request-state)))
          (user-error "Preparation cancelled or stale. No command submitted"))
        (setq proof-cancel-preparation nil)
        (funcall resume)))
    (kill-buffer log)))

(defun hottm-pg--prepare-command (resume)
  "Prepare a cold or changed HoTTM script before activating or queuing it.
RESUME captures the requested position and omit-proofs choice in PG."
  (when proof-cancel-preparation
    (user-error "Preparation pending. Use C-c C-c to cancel first"))
  (hottm-pg--check-environment)
  (let* ((script (current-buffer))
         (state (hottm-pg--request-state))
         (proc (and (eq script proof-script-buffer) (proof-shell-live-buffer)
                    (get-buffer-process proof-shell-buffer)))
         (old (and proc (process-get proc 'hottm-build)))
         (fresh (and old (hottm-pg--fresh-session-p old t))))
    (unless (equal state (hottm-pg--request-state))
      (user-error "Script or session changed during lookup. Repeat the command"))
    (if fresh
        (let ((hottm-pg--submission (cons script nil))) (funcall resume))
      (hottm-pg--start-preparation script state resume))))

(defun hottm-pg--start-preparation (script state resume)
  "Run Make outside the command loop and let C-c C-c detach this request."
  (when (or proof-shell-busy proof-action-list)
    (user-error "Wait for Rocq before preparing changed dependencies"))
  (let* ((default-directory hottm-pg--guarded-root)
         (command (hottm-pg--build-command))
         (log (generate-new-buffer "*HoTTM preparation*"))
         (started (float-time))
         (window (selected-window))
         (cancel (lambda ()
                   ;; A child may own the build lock. Detach the request
                   ;; and let Make finish safely, never submit its result.
                   (setq proof-cancel-preparation nil)
                   (message "Submission cancelled. Build continues in %s" (buffer-name log)))))
    (make-process
     :name "HoTTM dependencies" :buffer log :command command
     :connection-type 'pipe :noquery t :coding 'utf-8-unix
     :filter
     (lambda (build chunk)
       (when (buffer-live-p log)
         (internal-default-process-filter build chunk)
         (when (and (eq proof-cancel-preparation cancel)
                    (string-match "^\\(Waiting for the HoTTM build lock\\|Build lock acquired\\|Preparing Dune\\|Building Trocq\\)[^\n]*" chunk))
           (message "%s  C-c C-c cancels submission" (match-string 0 chunk)))))
     :sentinel
     (lambda (build _event)
       (when (and (memq (process-status build) '(exit signal))
                  (eq proof-cancel-preparation cancel))
         (unwind-protect
             (condition-case problem
                 (progn
                   (message "HoTTM preparation finished in %.2fs" (- (float-time) started))
                   (hottm-pg--finish-preparation build script window state cancel resume))
               (error (message "HoTTM: %s" (error-message-string problem))))
           (when (eq proof-cancel-preparation cancel)
             (setq proof-cancel-preparation nil))))))
    (setq proof-cancel-preparation cancel)
    (message "Preparing HoTTM in %s. C-c C-c cancels submission" (buffer-name log))))

(defun hottm-pg--launch-dependencies ()
  (when proof-cancel-preparation
    (user-error "HoTTM is preparing a command. Use C-c C-c to cancel"))
  ;; A restart immediately following recovery already has this guarded result.
  (unless (file-exists-p buffer-file-name)
    (user-error "Save this new HoTTM script before starting its Dune toplevel"))
  (if (and hottm-pg--recovering hottm-pg--prepared-session)
      (unless (hottm-pg--fresh-session-p hottm-pg--prepared-session)
        (user-error "Dependencies changed before restart. Repeat the command"))
    (setq hottm-pg--prepared-session (hottm-pg--prepare-dependencies))))

(defun hottm-pg--session-changes (old new)
  "Return a reason to restart the current prover, or nil."
  (cond
   ((not old) "previous session has no build record")
   ;; An existing session from the previous backend cannot unload its ML
   ;; modules. Native plugins and both rebuilt theories have ordinary entries.
   ((and (gethash "elpi" old) (not (gethash "elpi" new))) "previous transfer backend")
   ((not (equal (gethash "context" old) (gethash "context" new))) "toolchain or build directory")
   ((not (equal (gethash "flags" old) (gethash "flags" new))) "Dune toplevel arguments")
   (t
    (let ((libraries (gethash "libraries" new))
          (plugins (gethash "plugins" new))
          (changed (make-hash-table :test #'equal))
          packages)
      (maphash (lambda (file hash)
                 (unless (equal hash (gethash file libraries))
                   (puthash (file-name-base file) t changed)))
               (gethash "libraries" old))
      (maphash (lambda (package hash)
                 (unless (equal hash (gethash package plugins)) (push package packages)))
               (gethash "plugins" old))
      (when (or packages (> (hash-table-count changed) 0))
        (let ((session (hottm-pg--session)))
          (or (and packages
                   (let ((loaded (split-string (hottm-pg--query session "Print ML Modules"))))
                     (cl-intersection loaded packages :test #'equal)))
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
  (when proof-cancel-preparation
    (user-error "HoTTM is preparing a command. Use C-c C-c to cancel"))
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
              (unless (hottm-pg--fresh-session-p next)
                (user-error "Dependencies changed during replay. Stop at the checked boundary"))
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
    (setq-local proof-prepare-command-function #'hottm-pg--prepare-command)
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
