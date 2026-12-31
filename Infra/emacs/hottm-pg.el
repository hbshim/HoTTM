;;; hottm-pg.el --- Proof General editing for Rocq and HoTTM  -*- lexical-binding: t; -*-

;; Copyright (C) 2026  Hyungbo Shim

;; Keywords: languages, tools, help

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;; Load with (require 'hottm-pg) after installing Proof General.
;; See README.md beside this file for commands and project setup.

;;; Code:

(require 'cl-lib)
(require 'compile)
(require 'subr-x)
(require 'button)
(require 'help-mode)
(require 'eldoc)
(require 'project)
(require 'browse-url)
(require 'xref)
(require 'proof-general)

;; PG adds its Coq directory to load-path when the first .v buffer opens.
(declare-function coq-mode "coq-mode" ())
(declare-function coq-id-at-point "coq-queries" ())
(declare-function coq-query-result "coq-queries" (command))
(declare-function proof-shell-invisible-command "proof-shell" (cmd &optional wait invisiblecallback &rest flags))
(declare-function proof-shell-live-buffer "proof-shell" ())
(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function proof-unprocessed-begin "proof-script" ())
(declare-function proof-queue-or-locked-end "proof-script" ())
(declare-function coq-detect-rocq-cli "coq-system" (&optional coq-command))
(declare-function coq-detect-coqc "coq-system" ())
(declare-function coq-coqc-prog-args "coq-system" (loadpath &optional current-directory pre-v85))
(declare-function coq--user-set-p "coq-system" (symbol))
(defvar coq-compiler)
(defvar coq-compile-before-require)
(defvar coq-dependency-analyzer)
(defvar coq-load-path)
(defvar coq-prog-args)
(defvar coq-prog-env)
(defvar coq-prog-name)
(defvar coq-query-result-function)
(defvar coq-project-filename)
(defvar coq-use-project-file)
(defvar coq-mode-map)
(defvar proof-shell-buffer)
(defvar proof-script-buffer)
(defvar proof-shell-busy)
(defvar proof-shell-last-output)
(defvar proof-shell-last-output-kind)
(defvar hottm-pg--direct-input)

(declare-function proof-activate-scripting "proof-script" (&optional nosaves queuemode))
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-shell-exit "proof-shell" (&optional dont-ask))
(declare-function scomint-mode "scomint" ())
(defvar proof-assistant)
(defvar proof-omit-proofs-option)
(defvar proof-prog-name)

(defgroup hottm-pg nil
  "Mathematical editing with Proof General."
  :group 'proof-general)

(defcustom hottm-pg-environment-hook nil
  "Prepare a script's buffer-local toolchain before Proof General probes Rocq.
The default inherits the environment from Emacs."
  :type 'hook)

(defcustom hottm-pg-hints t
  "Enable live type hints and discovery for newly opened Rocq sessions."
  :type 'boolean)

(defcustom hottm-pg-syntax 'project
  "Where to enable the HoTTM vernacular and constructor indentation."
  :type '(choice (const :tag "HoTTM checkouts" project)
                 (const :tag "All Rocq buffers" t) (const :tag "Manual" nil)))

;;;; Rocq sessions, Dune and the script environment

(eval-and-compile
  (defconst hottm-pg--dune-top
    (expand-file-name "hottm-pg-dune-top"
                      (file-name-directory (or (bound-and-true-p byte-compile-current-file)
                                               load-file-name buffer-file-name)))))

(autoload 'hottm-pg-insert-readable-proof
  (expand-file-name "hottm-pg-readable" (file-name-directory hottm-pg--dune-top))
  "Insert or refresh a reading copy of the proof at point, omitting universes." t)

(defun hottm-pg--project-directory (&optional file emacs-root)
  "Find the nearest Dune or PG project for FILE, also stopping at EMACS-ROOT."
  (when-let* ((source (or file buffer-file-name)))
    (locate-dominating-file
     source (lambda (dir)
              (or (and emacs-root (file-equal-p dir emacs-root))
                  (file-exists-p (expand-file-name "dune-project" dir))
                  (when-let* ((marker (funcall coq-project-filename dir)))
                    ;; Dune can promote _RocqProject alongside a theory's dune file.
                    (not (and (equal marker "_RocqProject")
                              (file-exists-p (expand-file-name "dune" dir))
                              (locate-dominating-file dir "dune-project")))))))))

(defun hottm-pg-dune-root ()
  "Return the Dune root if it owns the visited Rocq source."
  (when-let* ((dir (hottm-pg--project-directory))
              ((file-exists-p (expand-file-name "dune-project" dir))))
    dir))

(defvar-local hottm-pg--environment-checked nil)
(defvar-local hottm-pg--guarded-root nil)
(defvar-local hottm-pg--prepared-session nil)
(declare-function hottm-pg-build-setup "hottm-pg-build" (root))
(defvar-local hottm-pg-before-compile-hook nil)
(defvar-local hottm-pg-compilation-finish-function nil)

(defun hottm-pg--ensure-environment (&optional loading-mode)
  "Prepare the source environment once per mode initialization.
LOADING-MODE also allows the initial lookup before `coq-mode' is defined."
  (when (and buffer-file-name (or loading-mode (derived-mode-p 'coq-mode))
             (not hottm-pg--environment-checked))
    (setq hottm-pg--environment-checked t)
    ;; A failing environment hook should still allow editing.
    (condition-case err
        (run-hooks 'hottm-pg-environment-hook)
      (error (display-warning 'hottm-pg (error-message-string err))))))

(defun hottm-pg--enter-mode ()
  "Prepare the first executable lookup while Emacs autoloads `coq-mode'."
  (unless (featurep 'coq-mode)
    (hottm-pg--ensure-environment t))
  (coq-mode))

(defun hottm-pg--setup ()
  "Set per-script defaults before applying directory and file variables."
  (setq-local compile-command '(hottm-pg--compile-command))
  (add-hook 'hack-local-variables-hook #'hottm-pg--dune-settings -10 t)
  (when hottm-pg-hints
    (condition-case problem
        (with-timeout (0.1 (error "Hint setup timed out"))
          (hottm-pg--setup-eldoc)
          (when (featurep 'hottm-pg-discovery)
            (add-hook 'completion-at-point-functions #'hottm-pg-completion-at-point -50 t)))
      (error (message "Rocq hints unavailable: %s" (error-message-string problem)))))
  ;; Frontends can cycle replacements without ever running the exit
  ;; function. Every accepted Rocq name must go through that function.
  (setq-local completion-category-overrides (copy-tree completion-category-overrides))
  (setf (alist-get 'cycle (alist-get 'hottm-pg-name completion-category-overrides)) nil)
  (when (or (eq hottm-pg-syntax t)
            (and (eq hottm-pg-syntax 'project) buffer-file-name
                 (locate-dominating-file default-directory "Infra/emacs/hottm-pg.el")))
    (hottm-pg-setup-syntax)))

(defun hottm-pg--dune-settings ()
  "Apply Dune defaults after file locals and before PG reads its project file."
  (when-let* (((not (file-remote-p default-directory))) (root (hottm-pg-dune-root)))
    ;; PG otherwise looks for both companion programs next to the launcher.
    (dolist (setting `((coq-use-project-file . nil) (coq-compile-before-require . nil)
                       (coq-prog-name . ,hottm-pg--dune-top)
                       (coq-compiler . "rocq") (coq-dependency-analyzer . "rocq")))
      (unless (local-variable-p (car setting))
        (set (make-local-variable (car setting)) (cdr setting))))
    (when (and (file-regular-p (expand-file-name "tools/live-build.py" root))
               (file-regular-p (expand-file-name "tools/native-transfer.py" root)))
      (require 'hottm-pg-build)
      (hottm-pg-build-setup root))))

;; The shell changes from scomint-mode to coq-shell-mode after process launch.
(defvar-local hottm-pg--launch-buffer nil)
(put 'hottm-pg--launch-buffer 'permanent-local t)

(defun hottm-pg--prepare-shell ()
  "Remember the script through PG's two successive shell modes."
  (when (derived-mode-p 'coq-mode)
    (let ((script (current-buffer)))
      (with-current-buffer (get-buffer-create (format "*%s*" (downcase proof-assistant)))
        (setq-local hottm-pg--launch-buffer script)
        (scomint-mode)))))

(defun hottm-pg--shell-setup ()
  "Inherit the source environment at launch and after PG installs its shell mode."
  (when-let* ((script hottm-pg--launch-buffer) ((buffer-live-p script)))
    (let* ((source (buffer-local-value 'buffer-file-name script))
           (dune (and source (equal (buffer-local-value 'coq-prog-name script)
                                    hottm-pg--dune-top)))
           (record (and dune (buffer-local-value 'hottm-pg--prepared-session script))))
      (setq-local default-directory (if dune (file-name-directory source)
                                      (buffer-local-value 'default-directory script))
                  exec-path (buffer-local-value 'exec-path script)
                  process-environment (with-current-buffer script
                                        (append coq-prog-env process-environment nil)))
      (when record
        (maphash #'setenv (gethash "environment" record))
        (setenv "COQPATH" nil))
      (if (derived-mode-p 'coq-shell-mode)
          (progn
            (when-let* (record (process (get-buffer-process (current-buffer))))
              (process-put process 'hottm-build record))
            (kill-local-variable 'hottm-pg--launch-buffer)
            ;; The Start menu can launch a shell before any script is active.
            (unless proof-script-buffer
              (with-current-buffer script (proof-activate-scripting))))
        (when dune
          (let ((root (buffer-local-value 'hottm-pg--guarded-root script)))
            (setenv "HOTTM_PG_GUARDED_ROOT" root)
            (setenv "HOTTM_PG_DUNE_FILE" (if root (file-relative-name (file-truename source) root)
                                           (file-name-nondirectory source)))))))))

(defun hottm-pg-restart-and-replay (&optional to-point)
  "Restart Rocq and replay to the previous processed position.
With a prefix argument, replay to the cursor instead."
  (interactive "P")
  (unless (derived-mode-p 'coq-mode)
    (user-error "Run this in a Coq buffer"))
  (require 'proof-shell)
  (require 'proof-script)
  (when proof-shell-busy
    (user-error "Wait for processing to finish, or interrupt it first"))
  (let ((script (current-buffer))
        (target (copy-marker (if to-point (point) (proof-unprocessed-begin)))))
    (unwind-protect
        (progn
          (when (buffer-live-p proof-shell-buffer)
            (proof-shell-exit t))
          (with-current-buffer script
            (save-restriction
              (widen)
              (save-excursion
                (goto-char target)
                (if (> (point) (point-min))
                    (let ((proof-omit-proofs-option nil))
                      (proof-assert-until-point))
                  (proof-activate-scripting nil 'advancing))))))
      (set-marker target nil))))

(defun hottm-pg--compile-command ()
  "Return the current source's Dune, Make or Rocq compilation command."
  (unless (and buffer-file-name (equal (file-name-extension buffer-file-name) "v"))
    (user-error "Visit a Rocq .v file to compile it"))
  (let* ((dir (or (hottm-pg--project-directory) default-directory))
         (build (cond ((file-exists-p (expand-file-name "dune-project" dir)) "dune build")
                      ((seq-some (lambda (name) (file-exists-p (expand-file-name name dir)))
                                 '("GNUmakefile" "makefile" "Makefile")) "make")
                      ((file-exists-p (expand-file-name "CoqMakefile" dir)) "make -f CoqMakefile"))))
    (if build
        (let ((target (file-name-with-extension (file-relative-name buffer-file-name dir) "vo")))
          (format "cd %s && %s %s"
                  (shell-quote-argument (file-local-name (expand-file-name dir)))
                  build (shell-quote-argument (concat "./" target))))
      ;; Compile may be the first command here while another prover is active.
      (let* ((proof-prog-name coq-prog-name)
             (compiler (cond ((coq--user-set-p 'coq-compiler) coq-compiler)
                             ((coq-detect-rocq-cli coq-prog-name) coq-prog-name)
                             (t (coq-detect-coqc))))
             (proof-prog-name compiler))
        (mapconcat #'shell-quote-argument
                   (append (list compiler) (coq-coqc-prog-args coq-load-path)
                           (list (concat "./" (file-relative-name buffer-file-name))))
                   " ")))))

(defun hottm-pg-compile ()
  "Save and compile this Rocq script using its local `compile-command'."
  (interactive)
  (unless (and buffer-file-name (derived-mode-p 'coq-mode))
    (user-error "Visit a Rocq script to compile it"))
  (run-hooks 'hottm-pg-before-compile-hook)
  (save-buffer)
  (let ((finish hottm-pg-compilation-finish-function)
        (save-predicate compilation-save-buffers-predicate)
        (buffer (compile (eval compile-command t))))
    (when finish
      (with-current-buffer buffer
        (setq-local compilation-save-buffers-predicate save-predicate)
        (add-hook 'compilation-finish-functions finish nil t)))
    buffer))

;;;; Rocq identifiers and session queries

(defvar hottm-pg--history nil)
(defvar hottm-pg--request 0)
(defvar hottm-pg--reading nil
  "Non-nil while this module sends a read-only query to Proof General.")
(defvar-local hottm-pg--eldoc-reply nil)

(defun hottm-pg--id-char-p (ch &optional initial)
  "Recognize a Rocq identifier character CH, optionally in INITIAL position."
  (and ch
       (let ((category (get-char-code-property ch 'general-category)))
         (or (memq ch '(?_ #xa0))
             (memq category '(Lu Ll Lt Lm Lo))
             (and (not initial)
                  (or (eq ch ?')
                      (and (memq category '(Nd Nl No Mn))
                           (not (memq ch '(?¹ ?² ?³ ?⁰ ?⁴ ?⁵ ?⁶ ?⁷ ?⁸ ?⁹))))))))))

(defun hottm-pg--name-p (name &optional single)
  (and (stringp name)
       (cl-every (lambda (part)
                   (and (> (length part) 0) (not (equal part "_"))
                        (hottm-pg--id-char-p (aref part 0) t)
                        (cl-every #'hottm-pg--id-char-p part)))
                 (if single (list name) (split-string name "\\." nil)))))

(defun hottm-pg--name-bounds (&optional partial)
  "Return the bounds of the Rocq name at point, including its qualifiers.
With PARTIAL allow a trailing dot for completion.  The live inventory
distinguishes a module prefix from a complete sentence at that position."
  (when (hottm-pg--code-p (point))
    (save-excursion
      (let ((pos (point)) begin)
        (while (or (hottm-pg--id-char-p (char-before))
                   (and (eq (char-before) ?.) (> (point) (1+ (point-min)))
                        (hottm-pg--id-char-p (char-before (1- (point))))
                        (or (hottm-pg--id-char-p (char-after) t)
                            (and partial (= (point) pos)))))
          (backward-char))
        (setq begin (point))
        (while (or (hottm-pg--id-char-p (char-after))
                   (and (eq (char-after) ?.) (> (point) begin)
                        (or (hottm-pg--id-char-p (char-after (1+ (point))) t)
                            (and partial (= (1+ (point)) pos)))))
          (forward-char))
        (let ((word (buffer-substring-no-properties begin (point))))
          (when (and (<= begin pos (point))
                     (or (and partial (equal word "_"))
                         (hottm-pg--name-p (if partial (string-remove-suffix "." word) word))))
            (cons begin (point))))))))

(defun hottm-pg--name-at-point ()
  (when-let* ((bounds (hottm-pg--name-bounds)))
    (buffer-substring-no-properties (car bounds) (cdr bounds))))

(declare-function coq-script-parse-cmdend-forward "coq-indent" (&optional limit))

(defun hottm-pg--term-bounds (begin &optional partial-end)
  "Find a single term after a known command head at BEGIN.
Use Proof General's sentence scanner.  PARTIAL-END is the end of a
possibly dotted prefix and must be inside this first sentence."
  (save-excursion
    (goto-char begin)
    (forward-comment (point-max))
    (let* ((case-fold-search nil)
           (start (cond
                   ((looking-at (concat "\\(?:Check\\|Compute\\|Eval[ \t]+cbv[ \t]+in"
                                        "\\|exact\\|refine\\|apply"
                                        "\\|Definition[ \t]+[[:alpha:]_][[:alnum:]_']*[ \t]*:=\\)"
                                        "[ \t\n\r]+"))
                    (match-end 0))
                   (partial-end (point))))
           ;; Insertion of a bare name on its own line is also supported
           ;; between commands. Don't swallow a subsequent command as its
           ;; argument. For known heads the whole term may span lines.
           (end (if (and partial-end (= start (point)) (<= (point) partial-end)
                         (save-excursion (goto-char partial-end) (looking-at "[ \t]*$"))
                         (or (= start partial-end)
                             (hottm-pg--name-p
                              (string-remove-suffix "."
                               (buffer-substring-no-properties start partial-end)))))
                    partial-end
                  (if (eq 'cmd (coq-script-parse-cmdend-forward))
                      (and (eq (char-before) ?.)
                           (if (eq (point) partial-end) (point) (1- (point))))
                    (point-max)))))
      (when (and start end (<= start end) (or (not partial-end) (<= partial-end end)))
        (cons start end)))))

(defun hottm-pg--single-term-p (text)
  "Reject vernacular boundaries and proof quotations in a query fragment.
Do not let a selected sentence, comment delimiter or embedded command
escape the surrounding read-only query.  Accept e.g. M.x and s.1."
  (not (string-match-p
        "\\.\\(?:[^[:alnum:]_']\\|\\'\\)\\|[(][*]\\|[*][)]\\|\"\\|\\_<ltac2?[ \t\n\r]*:"
        text)))

(defun hottm-pg--read-name (prompt)
  (unless (derived-mode-p 'coq-mode) (user-error "Visit a Rocq source buffer"))
  (let ((guess (hottm-pg--name-at-point)))
    (read-string prompt (and (hottm-pg--name-p guess) guess)
                 'hottm-pg--history)))

(defun hottm-pg--leaf (name)
  (car (last (split-string name "\\."))))

(defun hottm-pg--session ()
  ;; The PG backend can start a process.  Check the existing one first.
  (unless (and (eq (bound-and-true-p coq-query-result-function)
                   'coq-pg-query-result)
               (proof-shell-live-buffer)
               (with-current-buffer proof-shell-buffer
                 (derived-mode-p 'coq-shell-mode)))
    (user-error "No active Proof General Rocq session.  Process a Rocq command first"))
  ;; A foreground lookup can finish the short ElDoc request it overtook.
  ;; Leave ordinary proof processing under Proof General's control.
  (when (and proof-shell-busy (buffer-local-value 'hottm-pg--eldoc-reply proof-shell-buffer))
    (let ((hottm-pg--reading t)) (proof-shell-wait nil 1)))
  (when proof-shell-busy (user-error "Proof General is processing a command"))
  (list hottm-pg--request (get-buffer-process proof-shell-buffer)
        proof-script-buffer
        (when (buffer-live-p proof-script-buffer)
          (with-current-buffer proof-script-buffer (proof-unprocessed-begin)))))

(defun hottm-pg--check-session (session)
  (unless (equal session (hottm-pg--session))
    (user-error "The Rocq query or active script changed during lookup")))

(defun hottm-pg--query (session command &optional optional)
  (hottm-pg--check-session session)
  ;; This backend waits for the prompt and returns the complete shell
  ;; answer.  Its input omits the final dot.  It returns nil on errors.
  (let* ((hottm-pg--reading (concat command " .")) (reply (coq-query-result command)))
    (hottm-pg--check-session session)
    (cond
     ((eq proof-shell-last-output-kind 'interrupt)
      (user-error "Rocq interrupted %s" command))
     ((and (stringp reply) (not (eq proof-shell-last-output-kind 'error))
           (string-match-p "[^ \t\r\n]" reply))
      (string-trim-right reply "[\r\n]+"))
     ((and (string-prefix-p "Search (" command) (stringp reply)
           (not (eq proof-shell-last-output-kind 'error)))
      "No matching declarations.")
     ((not optional)
      (user-error "%s — %s" command
                  (if (and (eq proof-shell-last-output-kind 'error)
                           (stringp proof-shell-last-output))
                      (string-trim proof-shell-last-output)
                    "Rocq returned no complete answer"))))))

(defun hottm-pg--expanded (about)
  "Return (KIND . QUALIFIED-NAME) for the object described by ABOUT."
  (when (string-match "^Expands to: [ \t\n]*\\([A-Za-z]+\\)[ \t\n]+\\([^ \t\r\n()]+\\)" about)
    (cons (match-string 1 about) (match-string 2 about))))

;;;; Source navigation

(defun hottm-pg--dune-source (source)
  "Map SOURCE in the active Dune build directory back into its workspace."
  (when-let* ((root (and (buffer-live-p proof-script-buffer)
                         (with-current-buffer proof-script-buffer (hottm-pg-dune-root))))
              (build (with-current-buffer proof-shell-buffer (getenv "DUNE_BUILD_DIR")))
              (prefix (file-name-as-directory (file-truename (expand-file-name build root))))
              ((string-prefix-p prefix source))
              (context-end (string-search "/" source (length prefix))))
    (expand-file-name (substring source (1+ context-end)) root)))

(defun hottm-pg--library-file (session library)
  (when-let* (((hottm-pg--name-p library))
              (reply (hottm-pg--query session (concat "Locate Library " library) t))
              ((string-match "\\bfile[ \t\n]+\\(.+\\.\\(?:vo[sk]?\\|vio\\)\\)\\'" reply)))
    (let* ((object (expand-file-name (match-string 1 reply)
                                     (buffer-local-value 'default-directory proof-shell-buffer)))
           (source (concat (file-name-sans-extension (file-truename object)) ".v"))
           ;; Use Dune's physical path.  A logical library prefix need
           ;; not have the same components as the checkout directory.
           (workspace
            (when (string-match "\\`\\(.*?/\\)_build\\(?:-[^/]+\\)?/[^/]+/\\(.+\\)\\'" source)
              (let ((root (match-string 1 source)) (relative (match-string 2 source)))
                (when (or (file-exists-p (expand-file-name "dune-project" root))
                          (file-exists-p (expand-file-name "dune-workspace" root)))
                  (expand-file-name relative root))))))
      (cl-find-if (lambda (file) (and file (file-regular-p file) (file-readable-p file)))
                  (list (hottm-pg--dune-source source) workspace source
                        (concat (file-name-sans-extension object) ".v"))))))

(cl-defstruct hottm-pg--loc file name parent line column limit)

(defun hottm-pg--location (session about name parent)
  (cond
   ((string-match
     (concat "Declared in[ \t\n]+\\(?:library \\([^, \n]+\\)\\|File \"\\([^\"]+\\)\"\\)"
             ", line \\([0-9]+\\), characters \\([0-9]+\\)-[0-9]+")
     about)
    (let* ((library (match-string 1 about))
           (path (match-string 2 about))
           (line (string-to-number (match-string 3 about)))
           (column (string-to-number (match-string 4 about)))
           (file (if library (hottm-pg--library-file session library)
                   (let ((source (expand-file-name path (buffer-local-value
                                                         'default-directory proof-shell-buffer))))
                     (and (file-regular-p source) (file-readable-p source) source)))))
      (when file
        (make-hottm-pg--loc :file file :name name :parent parent
                              :line line :column column))))
   ((and (string-match-p "Declared in[ \t\n]+toplevel input," about)
         (buffer-live-p proof-script-buffer))
    ;; Toplevel offsets count PG's invisible protocol commands too.
    (with-current-buffer proof-script-buffer
      (when buffer-file-name
        (make-hottm-pg--loc :file buffer-file-name :name name :parent parent
                              :limit (copy-marker (proof-unprocessed-begin))))))))

(defconst hottm-pg--declaration-keyword
  (regexp-opt '("Definition" "Example" "Let" "Fixpoint" "CoFixpoint"
                "Theorem" "Lemma" "Fact" "Remark" "Corollary" "Proposition"
                "Inductive" "CoInductive" "Record" "Structure" "Class"
                "Instance" "Axiom" "Parameter" "Variable" "Hypothesis") 'symbols))

(defun hottm-pg--code-p (pos)
  (not (nth 8 (save-excursion (syntax-ppss pos)))))

(defun hottm-pg--word-at-p (pos name)
  (and pos (<= (point-min) pos) (<= (+ pos (length name)) (point-max))
       (not (hottm-pg--id-char-p (char-before pos)))
       (string= name (buffer-substring-no-properties pos (+ pos (length name))))
       (not (hottm-pg--id-char-p (char-after (+ pos (length name)))))
       (hottm-pg--code-p pos)))

(defun hottm-pg--keyword-before (pos)
  (save-excursion
    (goto-char pos)
    (skip-chars-backward " \t\n\r")
    (let ((end (point)))
      (skip-syntax-backward "w_")
      (when (and (looking-at hottm-pg--declaration-keyword) (= end (match-end 0)))
        (match-string-no-properties 0)))))

(defun hottm-pg--unique-declaration (name limit parent)
  (let ((regexp (concat (if parent
                            (regexp-opt '("Inductive" "CoInductive" "Record" "Structure" "Class") 'symbols)
                          hottm-pg--declaration-keyword)
                        "[ \t\r\n]+" (regexp-quote name)))
        hit ambiguous)
    (goto-char (point-min))
    (while (and (not ambiguous) (re-search-forward regexp limit t))
      (let ((pos (- (point) (length name))))
        (when (hottm-pg--word-at-p pos name)
          (if hit (setq ambiguous t)
            (setq hit (cons pos (hottm-pg--keyword-before pos)))))))
    (unless ambiguous hit)))

(defun hottm-pg--source-hit (loc)
  "Return (POSITION . SOURCE-KEYWORD) in the visiting buffer, if verified."
  (save-restriction
    (widen)
    (save-excursion
      (let* ((case-fold-search nil)
             (name (hottm-pg--loc-name loc))
             (parent (hottm-pg--loc-parent loc))
             (line (hottm-pg--loc-line loc))
             (limit (hottm-pg--loc-limit loc))
             (pos (when line
                    (goto-char (point-min))
                    (when (zerop (forward-line (1- line)))
                      (let ((byte (+ (position-bytes (point)) (hottm-pg--loc-column loc))))
                        (when (<= byte (position-bytes (line-end-position)))
                          (byte-to-position byte)))))))
        (if (and (hottm-pg--word-at-p pos name)
                 (or (not parent)
                     (save-excursion
                       (goto-char (+ pos (length name)))
                       (forward-comment (point-max))
                       (looking-at "[:({]"))))
            (cons pos (hottm-pg--keyword-before pos))
          ;; About supplies a projection's parent even for inline fields.
          (hottm-pg--unique-declaration
           (if parent (hottm-pg--leaf parent) name)
           (and limit (eq (marker-buffer limit) (current-buffer)) limit)
           parent))))))

(defun hottm-pg--visit-source (loc)
  (let* ((buffer (find-file-noselect (hottm-pg--loc-file loc)))
         (hit (with-current-buffer buffer (hottm-pg--source-hit loc))))
    (unless hit (user-error "The declaration can no longer be located unambiguously"))
    (xref-push-marker-stack)
    (pop-to-buffer buffer)
    (unless (<= (point-min) (car hit) (point-max)) (widen))
    (goto-char (car hit))))

;;;; Project-local declaration documentation

(defconst hottm-pg--documentation-file ".rocq-documentation.el")

(defun hottm-pg--project-root (file)
  "Find the innermost Rocq, Dune or Emacs project containing FILE."
  (let* ((dir (file-name-directory (file-truename file)))
         (project (project-current nil dir)))
    (hottm-pg--project-directory dir (and project (project-root project)))))

(defun hottm-pg--qualified-name-p (name)
  (and (hottm-pg--name-p name) (string-search "." name)))

(defun hottm-pg--doc-value ()
  "Read a list, ordinary string or keyword at point in the data buffer."
  (pcase (char-after)
    ((or ?\" ?:) (read (current-buffer)))
    (?\( (forward-char)
         (let (items)
           (forward-comment (point-max))
           (while (not (eq (char-after) ?\)))
             (push (hottm-pg--doc-value) items)
             (forward-comment (point-max)))
           (forward-char)
           (nreverse items)))
    ('nil (error "Unexpected end of documentation"))
    (_ (error "Expected a list, quoted string or keyword"))))

(defun hottm-pg--doc-forms (context visit)
  "Call VISIT with each data form and its bounds.  Label errors with CONTEXT."
  (goto-char (point-min))
  (with-syntax-table emacs-lisp-mode-syntax-table
    (condition-case err
        (progn
          (forward-comment (point-max))
          (while (not (eobp))
            (let* ((beg (point)) (value (hottm-pg--doc-value)))
              (funcall visit value beg (point)))
            (forward-comment (point-max))))
      (error (user-error "%s, line %d: %s" context (line-number-at-pos)
                         (error-message-string err))))))

(defun hottm-pg--check-reference (ref)
  (pcase ref
    ((pred stringp) ref)
    ((or `(,(or :file :url) ,(and (pred stringp) target))
         `(,(or :file :url) ,(and (pred stringp) target) ,(pred stringp)))
     (when (string-empty-p target) (error "Empty reference target")))
    (_ (error "Invalid documentation reference %S" ref))))

(defun hottm-pg--read-registry (file visit)
  "Read registry FILE into an empty buffer and VISIT its validated entries."
  (when (or (file-exists-p file) (file-symlink-p file))
    (let ((coding-system-for-read 'utf-8) (format-alist nil))
      (insert-file-contents file)))
  (let ((keys (make-hash-table :test #'equal)))
    (hottm-pg--doc-forms
     file
     (lambda (entry beg end)
       (pcase entry
         (`(,(and (pred hottm-pg--qualified-name-p) key) (:source ,source) . ,refs)
          (unless (and (stringp source) (string-suffix-p ".v" source)
                       (not (file-name-absolute-p source))
                       (not (member ".." (split-string source "/"))))
            (error "Expected a project-relative .v source for %s" key))
          (when (gethash key keys) (error "Duplicate entry for %s" key))
          (puthash key t keys)
          (mapc #'hottm-pg--check-reference refs)
          (funcall visit entry beg end))
         (_ (error "Expected (\"Qualified.name\" (:source \"path.v\") REFERENCE...)")))))))

(defun hottm-pg--registry-entry (file name)
  "Insert registry FILE into an empty buffer.  Return (ENTRY BEGIN END) for NAME."
  (let (found)
    (hottm-pg--read-registry
     file (lambda (entry beg end)
            (when (equal name (car entry)) (setq found (list entry beg end)))))
    found))

(defun hottm-pg--print-forms (forms separator)
  (let ((print-length nil) (print-level nil) (print-circle nil) (print-escape-newlines t))
    (mapconcat #'prin1-to-string forms separator)))

(defun hottm-pg--edit-references (name refs)
  (let* ((initial (hottm-pg--print-forms refs "\n"))
         (input (substring-no-properties
                 (read-string (format "Documentation for %s (text or reference forms): " name)
                              initial))))
    (cond
     ((string-blank-p input) nil)
     ((not (string-match-p "\\`[ \t\r\n]*[(\"]" input)) (list input))
     (t (with-temp-buffer
          (insert input)
          (let (result)
            (hottm-pg--doc-forms
             "Documentation input"
             (lambda (ref _beg _end)
               (hottm-pg--check-reference ref)
               (push ref result)))
            (nreverse result)))))))

(defun hottm-pg--write-registry (file)
  "Replace FILE atomically with the current data buffer."
  (let* ((target (file-truename file))
         (modes (file-modes target))
         (coding-system-for-write (if modes buffer-file-coding-system 'utf-8-unix))
         (tmp (make-temp-file (concat target "-"))))
    (unwind-protect
        (progn
          (write-region nil nil tmp nil 'silent)
          (set-file-modes tmp (or modes (logand #o666 (default-file-modes))))
          (rename-file tmp target (and modes t)))
      (when (file-exists-p tmp) (delete-file tmp)))))

(defun hottm-pg--save-entry (file entry previous)
  "Replace PREVIOUS with ENTRY in FILE, preserving text outside that entry."
  (let ((visiting (find-buffer-visiting file))
        (create-lockfiles t))
    (when (and visiting (buffer-modified-p visiting))
      (user-error "Save your pending edits in %s first" file))
    (lock-file file)
    (unwind-protect
        (with-temp-buffer
          (let ((current (hottm-pg--registry-entry file (car entry))))
            (unless (equal (car current) previous)
              (user-error "Documentation for %s changed during editing.  Reopen it" (car entry)))
            (unless (equal (car current) entry)
              (unless (file-writable-p file) (user-error "Cannot write %s" file))
              (if current
                  (progn (goto-char (nth 1 current))
                         (delete-region (point) (nth 2 current)))
                (goto-char (point-max))
                (unless (bolp) (insert "\n"))
                (unless (bobp) (insert "\n")))
              (insert "(" (hottm-pg--print-forms entry "\n ") ")")
              (when (eobp) (insert "\n"))
              (hottm-pg--write-registry file)
              (when (and (buffer-live-p visiting) (not (buffer-modified-p visiting)))
                (with-current-buffer visiting
                  (save-restriction
                    (widen)
                    ;; Refresh the data without processing modes or file-local variables.
                    (let ((inhibit-read-only t) (format-alist nil) (coding-system-for-read 'utf-8))
                      (insert-file-contents buffer-file-name t nil nil t))))))))
      (unlock-file file))))

;;;###autoload
(defun hottm-pg-edit-documentation (&optional name)
  "Edit documentation for NAME or the Rocq identifier at point.
Enter a paragraph directly, or a sequence of quoted paragraphs and
(:file PATH [LABEL]) or (:url URL [LABEL]) forms.  RET saves.  C-g cancels."
  (interactive)
  (unless (derived-mode-p 'coq-mode) (user-error "Visit a Rocq source buffer"))
  (cl-incf hottm-pg--request)
  (let ((name (or name (hottm-pg--name-at-point)))
        (session (hottm-pg--session)))
    (unless (hottm-pg--name-p name) (user-error "No Rocq identifier at point"))
    (unless (eq (current-buffer) proof-script-buffer)
      (user-error "Process a command in this buffer to resolve %s in its own session" name))
    (let* ((about (hottm-pg--query session (concat "About " name)))
           (full (cdr (hottm-pg--expanded about)))
           (loc (if (hottm-pg--qualified-name-p full)
                    (hottm-pg--location session about (hottm-pg--leaf full) nil)
                  (user-error "Rocq did not report a fully qualified declaration for %s" name)))
           (source (and loc (hottm-pg--loc-file loc)))
           (root (if (and source (string-suffix-p ".v" source))
                     (or (hottm-pg--project-root source)
                         (user-error "No project for the declaring source %s" source))
                   (user-error "Cannot locate the declaring .v source file for %s" full)))
           (file (expand-file-name hottm-pg--documentation-file root))
           (old (with-temp-buffer (car (hottm-pg--registry-entry file full))))
           (refs (hottm-pg--edit-references full (cddr old)))
           (relative (file-relative-name (file-truename source) (file-truename root))))
      (hottm-pg--check-session session)
      (hottm-pg--save-entry file `(,full (:source ,relative) ,@refs) old)
      (message "Saved documentation for %s in %s" full (abbreviate-file-name file)))))

(defun hottm-pg--references (full root)
  (when (and root (hottm-pg--qualified-name-p full))
    (let* ((file (expand-file-name hottm-pg--documentation-file root))
           (entry (with-temp-buffer (car (hottm-pg--registry-entry file full)))))
      (dolist (ref (cddr entry))
        (insert "\n\n")
        (pcase ref
          ((pred stringp) (insert ref))
          (`(:file ,path . ,labels)
           (let ((target (expand-file-name path root)))
             (insert-text-button (or (car labels) path) 'follow-link t 'help-echo target
                                 'action (lambda (_) (find-file-other-window target)))))
          (`(:url ,url . ,labels)
           (insert-text-button (or (car labels) url) 'follow-link t 'help-echo url
                               'action (lambda (_) (browse-url url)))))))))

;;;; Persistent Rocq help

(defconst hottm-pg--help "*Rocq Help*")
(defvar-local hottm-pg--topic nil)
(defvar-local hottm-pg--origin nil)

(define-derived-mode hottm-pg-help-mode help-mode "Rocq Help"
  "Browse declarations in the originating Proof General environment.")

(defun hottm-pg--help-source ()
  (interactive)
  (let ((source (next-button (point-min) t)))
    (unless (and source (button-get source 'hottm-pg-source))
      (user-error "No verified source location for this declaration"))
    (button-activate source)))

(defun hottm-pg--help-follow ()
  (interactive)
  (if-let* ((button (button-at (point))))
      (button-activate button)
    (let ((name (coq-id-at-point)))
      (unless (hottm-pg--name-p name) (user-error "No Rocq identifier at point"))
      (hottm-pg--describe name hottm-pg--origin))))

(keymap-set hottm-pg-help-mode-map "<remap> <help-view-source>" #'hottm-pg--help-source)
(keymap-set hottm-pg-help-mode-map "<remap> <help-follow-symbol>" #'hottm-pg--help-follow)

(defun hottm-pg--class (kind keyword parent)
  (cond (parent (concat "a projection of " parent))
        ((member keyword '("Definition" "Lemma" "Theorem" "Fact"
                           "Remark" "Corollary" "Proposition"))
         (concat "a " (downcase keyword)))
        (t (cdr (assoc kind '(("Inductive" . "an inductive type")
                              ("Constructor" . "a constructor")
                              ("Constant" . "a constant")
                              ("Variable" . "a variable")
                              ("Notation" . "a notation")))))))

(defun hottm-pg--page (session name)
  ;; Assemble the whole page off-screen.  A failed Print, C-g or a session
  ;; switch must leave the previous page and its history intact.
  (let* ((about (hottm-pg--query session (concat "About " name)))
         (check (hottm-pg--query session (concat "Check " name)))
         (definition (hottm-pg--query session (concat "Print " name)))
         (expanded (hottm-pg--expanded about))
         (full (cdr expanded))
         (parent (when (string-match " is a \\(?:primitive \\)?projection of \\([^ \t\r\n]+\\)" about)
                   (match-string 1 about)))
         (loc (hottm-pg--location session about (hottm-pg--leaf (or full name)) parent))
         (file (and loc (hottm-pg--loc-file loc)))
         (root (and file (hottm-pg--project-root file)))
         (hit (and file (with-current-buffer (find-file-noselect file)
                          (hottm-pg--source-hit loc))))
         (class (hottm-pg--class (car expanded) (cdr hit) parent))
         (metadata (if (string-match "\n[ \t]*\n" about)
                       (substring about (match-end 0)) about)))
    (with-temp-buffer
      (insert (propertize name 'face 'font-lock-function-name-face))
      (when class (insert " is " class))
      (cond
       (hit
        (insert (if class " in ‘" " is defined in ‘"))
        (insert-text-button (if root
                                (file-relative-name (file-truename file) (file-truename root))
                              (abbreviate-file-name file))
                            'help-echo (abbreviate-file-name file) 'follow-link t 'hottm-pg-source t
                            'action (lambda (_) (hottm-pg--visit-source loc)))
        (insert "’."))
       (file (insert (format "\nSource file: %s (position unverified)"
                             (abbreviate-file-name file))))
       ((string-match "Declared in[ \t\n]+\\([^\n]+\\)" about)
        (insert "\nDeclared in " (match-string 1 about)))
       (class (insert ".")))
      (insert "\n\n" check)
      (hottm-pg--references full root)
      (insert "\n\n" (propertize "Definition" 'face 'bold) "\n\n" definition)
      (unless (string-empty-p metadata)
        (insert "\n\n" (propertize "Additional information" 'face 'bold)
                "\n\n" metadata))
      (insert "\n")
      (buffer-string))))

(defun hottm-pg--show (page name origin &optional refresh)
  ;; Native Help history holds snapshots, including their buttons.  Only
  ;; refresh needs a live process.
  (with-current-buffer (get-buffer-create hottm-pg--help)
    (unless (derived-mode-p 'hottm-pg-help-mode) (hottm-pg-help-mode))
    (let ((help-xref-following t)
          (item (list #'hottm-pg--show page name origin)))
      (if refresh (setq help-xref-stack-item item)
        (help-setup-xref item t)))
    (setq-local hottm-pg--topic name hottm-pg--origin origin
                revert-buffer-function #'hottm-pg--refresh)
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert page)
      (goto-char (point-min))
      (set-buffer-modified-p nil)))
  ;; Let display-buffer update the native quit-restore information when
  ;; another source window reuses Help. History and refresh stay in Help.
  (let ((window (or (and (eq (window-buffer) (get-buffer hottm-pg--help))
                         (selected-window))
                    (display-buffer hottm-pg--help
                                    '((display-buffer-reuse-window display-buffer-pop-up-window)
                                      (inhibit-same-window . t))))))
    (when (window-live-p window)
      (set-window-point window 1)
      (set-window-start window 1)
      window)))

(defun hottm-pg--describe (name origin &optional refresh)
  (unless (hottm-pg--name-p name) (user-error "Enter a Rocq identifier or qualified name"))
  (unless (marker-buffer origin) (user-error "The originating Rocq buffer was closed"))
  (cl-incf hottm-pg--request)
  (save-selected-window
    (with-current-buffer (or (bound-and-true-p proof-script-buffer) (marker-buffer origin))
      (save-excursion
        (let* ((session (hottm-pg--session))
               (origin-file (buffer-local-value 'buffer-file-name (marker-buffer origin))))
          (when (and (not (eq (current-buffer) (marker-buffer origin))) origin-file buffer-file-name
                     (not (equal (hottm-pg--project-root origin-file)
                                 (hottm-pg--project-root buffer-file-name))))
            (user-error "The active Rocq script belongs to a different project"))
          (let ((page (hottm-pg--page session name)))
            (hottm-pg--check-session session)
            (hottm-pg--show page name origin refresh)))))))

(defun hottm-pg--refresh (&rest _)
  (hottm-pg--describe hottm-pg--topic hottm-pg--origin t))

;;;###autoload
(defun hottm-pg-describe (name)
  "Read a Rocq NAME at point and show its source, type and definition.
Select the Help window.  Type q to return to the originating window."
  (interactive (list (hottm-pg--read-name "Describe Rocq identifier: ")))
  (when-let* ((window (hottm-pg--describe name (point-marker)))
              ((window-live-p window)))
    (select-window window)))

;;;; Reviewed project renaming

(defcustom hottm-pg-rename-ignored-directories
  '("_build" "_build-*" ".trocq-dev" "vendor")
  "Directory component globs to omit from project-wide Rocq renames."
  :type '(repeat string))

(defun hottm-pg--resolved-name (name)
  ;; Only use an active script's interpretation to narrow its own rename.
  (when (and (eq (current-buffer) (bound-and-true-p proof-script-buffer))
             (proof-shell-live-buffer) (not proof-shell-busy))
    (when-let* ((about (hottm-pg--query (hottm-pg--session) (concat "About " name) t))
                (full (cdr (hottm-pg--expanded about)))
                ((hottm-pg--name-p full))
                ((equal (hottm-pg--leaf full) (hottm-pg--leaf name))))
      full)))

(defun hottm-pg--name-suffix-p (short long)
  (or (equal short long) (string-suffix-p (concat "." short) long)))

(defun hottm-pg--spelling (beg leaf)
  "Return the written qualified name ending with a complete LEAF at BEG."
  (let ((end (+ beg (length leaf))))
    (when (and (hottm-pg--word-at-p beg leaf)
               ;; Exclude module components in names such as leaf.member.
               (not (and (eq (char-after end) ?.)
                         (hottm-pg--id-char-p (char-after (1+ end)) t))))
      (save-excursion
        (goto-char beg)
        (while (and (eq (char-before) ?.)
                    (hottm-pg--id-char-p (char-before (1- (point)))))
          (backward-char)
          (while (hottm-pg--id-char-p (char-before)) (backward-char)))
        (buffer-substring-no-properties (point) end)))))

(defun hottm-pg--rename-files (project)
  (let* ((root (file-name-as-directory (file-truename (project-root project))))
         (ignore (mapconcat #'wildcard-to-regexp
                            hottm-pg-rename-ignored-directories "\\|"))
         (case-fold-search nil)
         (files (project-files project))
         eligible)
    ;; project-files also covers untracked sources in Git projects.  Include
    ;; new visiting buffers which have yet to acquire an on-disk entry.
    (dolist (buffer (buffer-list))
      (let ((file (buffer-local-value 'buffer-file-name buffer)))
        (when (and file (string-suffix-p ".v" file) (not (file-exists-p file)))
          (push file files))))
    (dolist (path files)
      (when (string-suffix-p ".v" path)
        (let* ((file (expand-file-name path (project-root project)))
               (true (file-truename file))
               (parts (split-string (file-relative-name true root) "/" t)))
          (when (and (string-prefix-p root true)
                     (not (file-symlink-p file))
                     (not (string-prefix-p ".#" (file-name-nondirectory file)))
                     (or (file-regular-p file) (find-buffer-visiting file))
                     (not (and hottm-pg-rename-ignored-directories
                               (cl-some (lambda (part) (string-match-p ignore part))
                                        (butlast parts)))))
            (push true eligible)))))
    (sort (delete-dups eligible) #'string<)))

(cl-defstruct hottm-pg--change at old new spelling)

(defun hottm-pg--source-changes (file leaf new target resolved)
  (let* ((case-fold-search nil)
         (buffer (or (find-buffer-visiting file)
                     (and (with-temp-buffer
                            (insert-file-contents file)
                            (search-forward leaf nil t))
                          (find-file-noselect file))))
         changes)
    (when buffer
      (with-current-buffer buffer
        (unless (derived-mode-p 'coq-mode)
          (user-error "Need Coq mode to review comments and strings in %s" file))
        (save-excursion
          (save-restriction
            (widen)
            (goto-char (point-min))
            (while (search-forward leaf nil t)
              (let* ((beg (- (point) (length leaf)))
                     (spelling (hottm-pg--spelling beg leaf)))
                (when (and spelling
                           (or (hottm-pg--name-suffix-p spelling target)
                               (and (not resolved)
                                    (hottm-pg--name-suffix-p target spelling))))
                  (push (make-hottm-pg--change
                         :at (copy-marker beg t) :old leaf :new new :spelling spelling)
                        changes))))))))
    (nreverse changes)))

(defun hottm-pg--editable-p (change)
  "Check the live buffer again before applying a reviewed CHANGE."
  (let* ((beg (marker-position (hottm-pg--change-at change)))
         (old (hottm-pg--change-old change))
         (end (+ beg (length old))))
    (and (not buffer-read-only)
         (verify-visited-file-modtime (current-buffer))
         (<= (point-min) beg end (point-max))
         (cl-loop for pos from beg below end never (get-char-property pos 'read-only))
         (derived-mode-p 'coq-mode) (>= beg (proof-queue-or-locked-end))
         (equal (hottm-pg--change-spelling change) (hottm-pg--spelling beg old)))))

(defun hottm-pg--review (change)
  (let ((at (hottm-pg--change-at change))
        (old (hottm-pg--change-old change))
        (written (hottm-pg--change-spelling change))
        (new (hottm-pg--change-new change)))
    (if (not (marker-buffer at)) 'unavailable
      (with-current-buffer (marker-buffer at)
        (save-excursion
          (save-restriction
            (widen)
            (if (not (hottm-pg--editable-p change)) 'unavailable
              (pop-to-buffer-same-window (current-buffer))
              (goto-char at)
              (let ((overlay (make-overlay at (+ at (length old))))
                    (prompt (format "Textual match %s:%d  %s → %s? [y/n/q] "
                                    (buffer-name) (line-number-at-pos)
                                    written (concat (string-remove-suffix old written) new))))
                (overlay-put overlay 'face 'query-replace)
                (unwind-protect
                    (pcase (read-char-choice prompt '(?y ?n ?q))
                      (?q 'quit)
                      (?n 'skip)
                      (?y
                       (if (not (hottm-pg--editable-p change)) 'unavailable
                         (undo-boundary)
                         (atomic-change-group
                           (goto-char at)
                           (delete-region (point) (+ (point) (length old)))
                           (insert new))
                         (undo-boundary)
                         'changed)))
                  (delete-overlay overlay))))))))))

;;;###autoload
(defun hottm-pg-rename (old new)
  "Review a textual rename of OLD to the unqualified leaf name NEW.
Use project.el's .v files and keep written qualifiers.  A qualified target
includes bare occurrences that can be shadowed.  Review their scope and any
generated or public interfaces yourself.  PG's About can narrow qualified
matches in its active script.  This command does not resolve individual uses.
Comments, strings, protected proof text and build copies are skipped.
Use y, n or q for each occurrence.  Save or undo in each visiting buffer."
  (interactive (let ((old (hottm-pg--read-name "Rocq name to rename: ")))
                 (list old (read-string (format "New unqualified name for %s: " old)))))
  (unless (and (derived-mode-p 'coq-mode) (hottm-pg--name-p old)
               (hottm-pg--name-p new t))
    (user-error "Rename needs a Rocq source buffer, an identifier and a new unqualified name"))
  (let* ((leaf (hottm-pg--leaf old))
         (project (or (project-current) (user-error "No Emacs project for this Rocq buffer")))
         (resolved (hottm-pg--resolved-name old))
         (target (or resolved old)))
    (when (equal leaf new) (user-error "The old and new leaf names are identical"))
    (let* ((changes (cl-mapcan (lambda (file)
                                 (hottm-pg--source-changes file leaf new target resolved))
                               (hottm-pg--rename-files project)))
           (changed 0) (skipped 0) (unavailable 0))
      (if (null changes)
          (message "No matching Rocq source occurrences")
        (message "Textual rename of %s.  Review scope at each match, including local bindings." target)
        (save-window-excursion
          (catch 'finished
            (dolist (change changes)
              (pcase (hottm-pg--review change)
                ('changed (cl-incf changed))
                ('skip (cl-incf skipped))
                ('unavailable (cl-incf unavailable))
                ('quit (throw 'finished t))))))
        (message "Rocq rename: %d changed in buffers, %d declined, %d protected, stale or conflicting, %d unreviewed"
                 changed skipped unavailable (- (length changes) changed skipped unavailable))))))

;;;; Named-field construction

(defun hottm-pg--structure-names (text pattern)
  "Collect Rocq identifiers matched by the first group of PATTERN in TEXT."
  (let ((start 0) names)
    (while (string-match pattern text start)
      (let ((name (match-string 1 text)))
        (setq start (match-end 0))
        (when (hottm-pg--name-p name) (push name names))))
    (nreverse names)))

(defun hottm-pg--locate-global (session name kind)
  ;; Locate resolves global names even when About would find a hypothesis.
  (when-let* ((reply (hottm-pg--query session (concat "Locate " name) t))
              ((string-match (concat "\\`" kind "[ \t\n]+\\([^[:space:]]+\\)") reply)))
    (match-string 1 reply)))

(defun hottm-pg--projection-owner (session field)
  (when-let* ((about (hottm-pg--query session (concat "About " field) t))
              ((string-match "\\bis a \\(?:primitive \\)?projection of[ \t\n]+\\([^[:space:]]+\\)"
                             about)))
    (match-string 1 about)))

(defun hottm-pg--assignable-field-p (session field)
  ;; Rocq rejects defined fields, and records containing anonymous fields.
  (hottm-pg--query session (format "Check {| %s := _ |}" field) t))

(defun hottm-pg--structures (session)
  ;; Search prints either bare names or name/type pairs, according to the
  ;; current Search Output Name Only setting.
  (let* ((result (hottm-pg--query session "Search [ is:Field | is:Method ]" t))
         (fields (hottm-pg--structure-names (or result "")
                                          "^\\([^[:space:]:]+\\)\\(?:[ \t]*:\\|[ \t]*$\\)"))
         owners)
    (dolist (field fields)
      (when-let* ((full (hottm-pg--locate-global session field "Constant"))
                  (owner (hottm-pg--projection-owner session full)))
        (push full (alist-get owner owners nil nil #'equal))))
    (cl-remove-if-not (lambda (entry)
                        (cl-some (lambda (field) (hottm-pg--assignable-field-p session field))
                                 (cdr entry)))
                      owners)))

(defun hottm-pg--field-spelling (session name full)
  ;; Prefer the enclosing module when an Import also makes the field bare.
  ;; Keep toplevel declarations portable across the REPL and compilation.
  (if (string-search "." name) name
    (let ((module (cadr (reverse (split-string full "\\.")))))
      (if (or (null module) (equal module "Top")
              (equal module (file-name-base (or buffer-file-name ""))))
          name
        (let* ((qualified (concat module "." name))
               (about (hottm-pg--query session (concat "About " qualified) t)))
          (if (and about (equal full (cdr (hottm-pg--expanded about)))) qualified name))))))

(defun hottm-pg--structure-fields (session choice structures)
  (unless (hottm-pg--name-p choice) (user-error "Enter a Rocq structure name"))
  (let* ((ref (if (assoc choice structures)
                  (hottm-pg--locate-global session choice "Inductive")
                choice))
         (about (and ref (hottm-pg--query session (concat "About " ref))))
         (owner (and about (car (hottm-pg--structure-names about "\\`\\([^[:space:]:@]+\\)")))))
    (unless (and owner (equal "Inductive" (car (hottm-pg--expanded about))))
      (user-error "%s is not an inductive structure" choice))
    ;; Print lists the projections in declaration order, even for inductive
    ;; records displayed in constructor syntax.  Mutual blocks also list
    ;; arguments of other inductives, so verify each projection's owner.
    (let* ((printed (hottm-pg--query session (concat "Print " ref)))
           (names (hottm-pg--structure-names printed "^Arguments[ \t\n]+\\([^[:space:]]+\\)"))
           (known (cdr (assoc owner structures)))
           fields)
      (dolist (name names)
        (when-let* ((full (hottm-pg--locate-global session name "Constant"))
                    ((equal owner (hottm-pg--projection-owner session full))))
          (setq known (remove full known))
          (when (hottm-pg--assignable-field-p session full)
            (push (hottm-pg--field-spelling session name full) fields))))
      (unless fields (user-error "%s has no reported assignable fields" choice))
      (when (cl-some (lambda (field) (hottm-pg--assignable-field-p session field)) known)
        (user-error "Rocq did not print all field arguments for %s" choice))
      (nreverse fields))))

(defun hottm-pg--parent-at-point ()
  "Read the head of a parent application following point."
  (save-excursion
    (forward-comment (point-max))
    (when (looking-at ":>")
      (forward-char 2)
      (forward-comment (point-max))
      (when (eq (char-after) ?@) (forward-char))
      (hottm-pg--name-at-point))))

(defun hottm-pg--inheritance-context ()
  "Return (PARENT BEGIN END) in a parent inventory, skipping term binders."
  (save-excursion
    (let ((pos (point)) (limit (proof-queue-or-locked-end)))
      (when (eq (char-after) ?\() (forward-char))
      (when-let* ((open (nth 1 (syntax-ppss)))
                  ((and (>= open limit) (eq (char-after open) ?\()
                        (hottm-pg--code-p open)))
                  (close (ignore-errors (scan-sexps open 1)))
                  ((<= pos close))
                  (body (hottm-pg--eldoc-text (1+ open) (1- close)))
                  ((or (string-search ";" body) (string-match-p "::?=" body)
                       (string-empty-p (string-trim body))))
                  (owner (progn (goto-char close) (hottm-pg--parent-at-point))))
        (list owner (1+ open) (1- close))))))

(defun hottm-pg--inherited-fields (session owner)
  "Read the checked inventory and cross-check it against the field rows."
  (unless (hottm-pg--name-p owner) (user-error "Expected a structure name"))
  (let* ((case-fold-search nil)
         (reply (hottm-pg--query session (concat "Print Structure " owner)))
         (rows (hottm-pg--structure-names reply "^Field \\([^[:space:]]+\\)"))
         (names (and (string-match "^Fields ( \\([^)]+\\) )$" reply)
                     (split-string (match-string 1 reply) "; "))))
    (unless (and names (equal names rows)
                 (cl-every (lambda (s) (hottm-pg--name-p s t)) names))
      (user-error "Incomplete field inventory for %s" owner))
    names))

(defun hottm-pg--remaining-fields (fields text)
  "Check inherited names on the right and preserve both kinds of rename."
  (dolist (item (split-string (string-remove-suffix ";" (string-trim text)) ";" nil))
    (let* ((parts (split-string (string-trim item) "::?=" nil "[ \t\r\n]+"))
           (name (car (last parts))))
      (unless (and (<= 1 (length parts) 2)
                   (cl-every (lambda (s) (hottm-pg--name-p s t)) parts)
                   (member name fields))
        (user-error "Invalid or repeated inherited field %s" item))
      (setq fields (remove name fields))))
  fields)

(defun hottm-pg--insert-inheritance (session)
  "Insert a complete inheritance list, or append missing fields in place."
  (let* ((pos (point)) (tick (buffer-chars-modified-tick))
         (context (hottm-pg--inheritance-context))
         (known (or (car context) (hottm-pg--parent-at-point)))
         (owner (or known (completing-read "Parent structure: " (hottm-pg--structures session))))
         (fields (hottm-pg--inherited-fields session owner)))
    (hottm-pg--check-session session)
    (unless (and (eq (current-buffer) (nth 2 session)) (= pos (point))
                 (= tick (buffer-chars-modified-tick)) (>= pos (proof-queue-or-locked-end)))
      (user-error "Inheritance target changed during discovery"))
    (atomic-change-group
      (if context
          (pcase-let* ((`(,_ ,beg ,end) context)
                       (text (string-trim (hottm-pg--eldoc-text beg end)))
                       (missing (if (string-empty-p text) fields
                                  (hottm-pg--remaining-fields fields text))))
            (when missing
              (goto-char end)
              (skip-chars-backward " \t\n\r" beg)
              (insert (cond ((string-empty-p text) " ")
                            ((string-suffix-p ";" text) " ") (t "; "))
                      (string-join missing "; "))))
        (when (hottm-pg--id-char-p (char-before)) (insert " "))
        (insert "( " (string-join fields "; ") (if (cdr fields) " )" "; )"))
        (cond ((not known) (insert " :> " owner))
              ((looking-at ":>") (insert " ")))))))

(defun hottm-pg-insert-structure (&optional inherit)
  "Choose a record in the active Rocq script and insert its named fields.
Each assignable field gets an ordinary Rocq hole.  With a prefix argument,
insert the inherited fields before :> Parent, complete an existing list
without replacing renames, or choose a parent and insert both parts."
  (interactive "*P")
  (unless (and (derived-mode-p 'coq-mode)
               (eq (current-buffer) (bound-and-true-p proof-script-buffer)))
    (user-error "Visit the active Proof General Rocq script"))
  (let ((session (hottm-pg--session)))
    (when (< (point) (proof-queue-or-locked-end))
      (user-error "Place point in the unprocessed script"))
    (if inherit (hottm-pg--insert-inheritance session)
      (hottm-pg--insert-literal session))))

(defun hottm-pg--constructor-fields (session)
  "Read branch literals, including nullary constructors, from Rocq."
  (let ((reply (or (hottm-pg--query session "Print Prod Constructors" t) ""))
        rows)
    (dolist (line (split-string reply "\n" t))
      (when (string-match "\\`Constructor \\([^ ]+\\) ( \\([^)]*\\) )\\'" line)
        (let ((owner (match-string 1 line))
              (names (split-string (match-string 2 line) "; " t)))
          (when (and (hottm-pg--name-p owner)
                     (cl-every (lambda (s) (hottm-pg--name-p s t)) names))
            (push (cons owner names) rows)))))
    (nreverse rows)))

(defun hottm-pg--insert-branch (session branch)
  "Validate BRANCH as a constructor literal in the current proof."
  (let* ((marker (concat (car branch) ".literal"))
         (fields (mapcar (lambda (name) (concat name " := _")) (cdr branch)))
         (start (current-column)))
    (hottm-pg--query session
                     (concat "Check " marker
                             (when fields (concat " {| " (string-join fields "; ") " |}"))))
    (atomic-change-group
      (insert marker)
      (when fields
        (insert "\n")
        (indent-to (+ start 2))
        (insert "{| " (car fields))
        (dolist (field (cdr fields))
          (insert ";\n")
          (indent-to (+ start 5))
          (insert field))
        (insert " |}")))))

(defun hottm-pg--insert-literal (session)
  (let* ((structures (hottm-pg--structures session))
         (branches (hottm-pg--constructor-fields session))
         ;; A fully qualified name also works when Search Blacklist hides
         ;; its fields.  Rocq validates either choice before insertion.
         (owner (completing-read "Structure: " (append branches structures)))
         (branch (assoc owner branches)))
    (if branch (hottm-pg--insert-branch session branch)
      (hottm-pg--insert-record session owner structures branches))))

(defun hottm-pg--insert-record (session owner structures branches)
  (let* ((fields (hottm-pg--structure-fields session owner structures))
         (first (car fields))
         (full (if (string-search "." first) first
                 (hottm-pg--locate-global session first "Constant")))
         (module (and full (string-search "." full)
                      (string-join (butlast (split-string full "\\." t)) ".")))
         (short (mapcar #'hottm-pg--leaf fields))
         (labels (lambda (xs) (mapcar (lambda (x) (concat x " := _")) xs)))
         (native (hottm-pg--query session
                   (format "Check {| %s |}" (string-join (funcall labels fields) "; "))))
         ;; For branch data the marker builds the enclosing inductive.
         ;; Native qualified record syntax keeps the chosen Data type.
         (marker (and module (not (assoc module branches))
                      (not (and (string-suffix-p ".Data" owner)
                                (assoc (string-remove-suffix ".Data" owner) branches)))
                      (concat module ".literal")))
         (checked (and marker (hottm-pg--query session
                                (format "Check %s {| %s |}" marker
                                        (string-join (funcall labels short) "; ")) t)))
         ;; A plain record's module may define a function named literal.
         ;; In that case the checked term must print as the native record.
         (scoped (and checked (or (not (hottm-pg--locate-global session marker "Constant"))
                                  (equal checked native))))
         (assignments (funcall labels (if scoped short fields)))
         (start (current-column)))
    (atomic-change-group
      (when scoped
        (insert module ".literal\n")
        (indent-to (+ start 2)))
      (let ((column (+ (current-column) 3)))
        (insert "{| " (car assignments))
        (dolist (assignment (cdr assignments))
          (insert ";\n")
          (indent-to column)
          (insert assignment))
        (insert " |}")))))

;;;; Live Rocq ElDoc

(defvar-local hottm-pg--eldoc-generation 0)
(defvar-local hottm-pg--eldoc-deferred nil)

(defvar-local hottm-pg--observer-failure nil)
(defvar scomint-input-observer)
(defvar scomint-output-observer)
(defvar scomint-observer-failed)
(defvar proof-marker)
(declare-function hottm-pg--observe-input "hottm-pg-discovery" (&rest args))

(defun hottm-pg--invalidate-hints (observer)
  (setq hottm-pg--observer-failure observer
        hottm-pg--eldoc-deferred nil hottm-pg--eldoc-reply nil
        hottm-pg--direct-input 'unknown)
  (cl-incf hottm-pg--eldoc-generation))

(defun hottm-pg--input ()
  ;; A direct shell RET has no script action.  Only the discovery observer
  ;; can tell whether its prompt will be sufficient to recover the state.
  (when (and (markerp proof-marker) (equal (marker-position proof-marker) (point)))
    (hottm-pg--eldoc-input))
  (when (featurep 'hottm-pg-discovery) (hottm-pg--observe-input)))

(declare-function scomint--notify "scomint" (observer &rest args))

(defun hottm-pg--init-hints ()
  "Attach optional observers to the current shell."
  (setq-local scomint-input-observer #'hottm-pg--input
              scomint-output-observer #'hottm-pg--eldoc-output))

(defun hottm-pg--init-shell ()
  "Set up shell-local hints and request native completion once."
  (if (not (and hottm-pg-hints (fboundp 'scomint--notify)))
      (hottm-pg--invalidate-hints 'disabled)
    (setq-local scomint-observer-failed #'hottm-pg--invalidate-hints)
    (scomint--notify #'hottm-pg--init-hints)
    ;; A malformed -l file used to terminate Rocq before its first prompt.
    ;; Use one fixed command on the normal queue. Only an acknowledged error
    ;; permits continuing without native completion. Never replay the send.
    (when (and (not hottm-pg--observer-failure) (featurep 'hottm-pg-discovery)
               (buffer-live-p proof-script-buffer)
               (buffer-local-value 'hottm-pg--guarded-root proof-script-buffer))
      (proof-shell-invisible-command "Declare ML Module \"HoTTM.discovery\"."
                                     t #'ignore 'no-response-display 'no-error-display)
      (when (eq proof-shell-last-output-kind 'error)
        (message "Native completion unavailable. Using Rocq Search")))))

(defun hottm-pg--eldoc-input ()
  ;; Every other PG command can change the proof or printing environment,
  ;; even an invisible command at the same script position.
  (unless hottm-pg--reading
    (setq hottm-pg--direct-input nil)
    (cl-incf hottm-pg--eldoc-generation)
    ;; Emacs 30 remembers only buffer, edit tick and point.  Proof processing
    ;; can change the meaning at an unmoved cursor in an unedited buffer.
    (when (and (boundp 'eldoc--last-request-state)
               (eq proof-script-buffer (car-safe eldoc--last-request-state))
               (eq proof-script-buffer (window-buffer (selected-window))))
      (setq eldoc--last-request-state nil)
      (with-current-buffer proof-script-buffer
        (when eldoc-mode (eldoc-schedule-timer))))))

(defun hottm-pg--eldoc-output (_chunk)
  ;; Run after PG has received the prompt and released its queue.  PG skips
  ;; an action's success callback on errors (including an ill-typed literal).
  (unless proof-shell-busy
    (let ((reply hottm-pg--eldoc-reply) (next hottm-pg--eldoc-deferred))
      (setq hottm-pg--eldoc-reply nil hottm-pg--eldoc-deferred nil)
      (when (and reply (not (eq proof-shell-last-output-kind 'interrupt)))
        (run-at-time 0 nil reply
                     (unless (eq proof-shell-last-output-kind 'error)
                       proof-shell-last-output)))
      (when (and next (not (eq proof-shell-last-output-kind 'interrupt)))
        (run-at-time 0 nil next)))))

(defun hottm-pg--eldoc-query (command callback)
  ;; The asynchronous form of the invisible query used by coq-pg-query-result.
  (with-current-buffer proof-shell-buffer (setq hottm-pg--eldoc-reply callback))
  (let ((hottm-pg--reading (concat command " .")))
    (proof-shell-invisible-command hottm-pg--reading nil #'ignore
                                  'no-response-display 'no-error-display
                                  'no-goals-display 'dont-show-when-silent)))

(defun hottm-pg--eldoc-environment ()
  (when (and (buffer-live-p proof-shell-buffer)
             (not (buffer-local-value 'hottm-pg--observer-failure proof-shell-buffer))
             (eq (current-buffer) (bound-and-true-p proof-script-buffer))
             (not proof-shell-busy))
    (when-let* ((session (ignore-errors (hottm-pg--session))))
      (cons (buffer-local-value 'hottm-pg--eldoc-generation proof-shell-buffer) session))))

(defun hottm-pg--eldoc-about-type (reply)
  ;; About also describes proof locals ("h:type"), aliases with an expanded
  ;; signature, and explicit universe constraints.
  (when reply
    (let* ((expanded (string-match "^Expanded type for implicit arguments\n" reply))
           (body (if expanded (substring reply (match-end 0)) reply)))
      (when (string-match
             "\\`[^[:space:]:@]+\\(?:@{[^}]*}\\)?[[:space:]]*:[[:space:]]*" body)
        (let ((beg (match-end 0)))
          (string-trim-right (substring body beg (string-match "\n[ \t]*\n" body beg))))))))

(defun hottm-pg--eldoc-hole-type (reply)
  ;; The evar context ends in "|- TYPE]".  Retain Rocq's line breaks.
  ;; Ambiguous turnstiles or remaining evars cannot certify an expected type.
  (when (and reply (string-match "^\\?hottm_pg_eldoc_field[[:space:]]*:[[:space:]]*\\[" reply))
    (let* ((beg (match-end 0))
           (end (string-match "\n\\(?:\\?[^[:space:]]+[[:space:]]*:\\|(\\*\\)" reply beg))
           (entry (string-trim-right (substring reply beg end))))
      (when (and (string-suffix-p "]" entry) (string-match "|-[[:space:]]*" entry))
        (let ((type (string-trim (substring entry (match-end 0) -1))))
          (unless (or (string-empty-p type) (string-match-p "?\\||-" type)) type))))))

(defun hottm-pg--eldoc-text (beg end)
  "Read a short term fragment, separating tokens at Rocq comments."
  (save-excursion
    (goto-char beg)
    (let (pieces)
      (while (search-forward "(*" end t)
        (let ((start (- (point) 2)))
          (when (hottm-pg--code-p start)
            (push (buffer-substring-no-properties beg start) pieces)
            (push " " pieces)
            (goto-char start)
            (forward-comment 1)
            (setq beg (point)))))
      (push (buffer-substring-no-properties beg end) pieces)
      (apply #'concat (nreverse pieces)))))

(defun hottm-pg--literal-marker (open)
  "Return the owner and start of the marker preceding OPEN."
  (save-excursion
    (goto-char open)
    (forward-comment (- (point-max)))
    (let ((end (point)))
      (while (and (> (point) (point-min))
                  (or (eq (char-before) ?.) (hottm-pg--id-char-p (char-before))))
        (backward-char))
      (let ((name (buffer-substring-no-properties (point) end)))
        (when (string-suffix-p ".literal" name)
          (let ((owner (string-remove-suffix ".literal" name)))
            (when (hottm-pg--name-p owner) (cons owner (point)))))))))

(defun hottm-pg--eldoc-field-query (open beg label marker)
  ;; Only specialize a direct term in the live context.  An unprocessed
  ;; binder or an earlier sentence can give an existing name a new meaning.
  (let ((boundary (proof-unprocessed-begin)))
    (when (and (<= boundary open) (< (- open boundary) 2048))
      (let* ((before (string-trim (hottm-pg--eldoc-text boundary (or (cdr marker) open))))
             (prefix (hottm-pg--eldoc-text (+ open 2) beg))
             ;; Only copy simple term text.  A dot must continue a qualified
             ;; name, and a tactic quotation cannot occur in a field value.
             (tokens "\\(?:[[:alnum:]_'()@[:space:]]\\|\\.[[:alpha:]_]\\|=>\\)")
             (parens "\\(?:['(]\\|[[:space:]]\\)*\\'")
             type)
        (when (and
               (string-match-p (concat "\\`\\(?:" tokens "\\|;\\|:=\\)*\\'") prefix)
               (or (string-match-p
                    (concat "\\`\\(?:[-+*]+[[:space:]]*\\)?"
                            "\\(?:\\(?:refine\\|exact\\|Check\\)\\_>[[:space:]]*\\)?" parens)
                    before)
                   (and (string-match
                         (concat "\\`\\(?:Definition\\|Example\\|Let\\)[[:space:]]+[[:word:]_']+"
                                 "[[:space:]]*\\(?::[[:space:]]*\\(" tokens "+?\\)\\)?"
                                 "[[:space:]]*:=" parens) before)
                        (progn (setq type (match-string 1 before)) t))))
          (let ((literal (concat (when marker (concat (car marker) ".literal "))
                                 "{| " prefix label " := ?[hottm_pg_eldoc_field] |}")))
            (concat "Timeout 1 Check " (if type (concat "(" literal " : " type ")") literal))))))))

(defun hottm-pg--eldoc-field (pos name)
  "Return the field label and its query at a label or its single hole.
Use `projection' when only the general signature can be determined."
  (when-let* ((open (nth 1 (syntax-ppss)))
              ((eq (char-after open) ?{)) ((eq (char-after (1+ open)) ?|))
              ((< (- pos open) 4096)))
    (save-excursion
      (goto-char
       (catch 'separator
         (while (search-backward ";" (+ open 2) t)
           (let ((state (syntax-ppss)))
             (when (and (eq open (nth 1 state)) (not (nth 8 state)))
               (throw 'separator (1+ (point))))))
         (+ open 2)))
      (forward-comment (point-max))
      (when (looking-at "\\([^[:space:]():;|{}]+\\)[ \t\n]*:=")
        (let ((beg (point)) (label (match-string-no-properties 1))
              (end (match-end 1)) (rhs (match-end 0)))
          (goto-char rhs)
          (forward-comment (point-max))
          (when (and (hottm-pg--name-p label)
                     (or (and (equal name label) (<= beg pos end))
                         (and (equal name "_") (looking-at "_\\_>")
                              (<= (point) pos (1+ (point)))
                              (save-excursion
                                (forward-char) (forward-comment (point-max))
                                (or (eobp) (looking-at-p ";\\||}"))))))
            (let* ((marker (hottm-pg--literal-marker open))
                   (field (if marker (concat (car marker) "." label) label)))
              (cons field (or (hottm-pg--eldoc-field-query open beg label marker) 'projection)))))))))

(defun hottm-pg--eldoc-target ()
  (when (and (or (hottm-pg--id-char-p (char-after))
                 (hottm-pg--id-char-p (char-before)))
             (hottm-pg--code-p (point)))
    (when-let* ((name (or (hottm-pg--name-at-point)
                          (and (or (eq (char-before) ?_) (eq (char-after) ?_)) "_"))))
      (or (hottm-pg--eldoc-field (point) name)
          (and (hottm-pg--name-p name) (list name))))))

(defvar-local hottm-pg--eldoc-cache nil)
(defvar-local hottm-pg--eldoc-cache-environment nil)

(defun hottm-pg--eldoc-lookup (target environment current callback)
  (unless (equal environment hottm-pg--eldoc-cache-environment)
    (setq hottm-pg--eldoc-cache nil hottm-pg--eldoc-cache-environment environment))
  (let* ((script (current-buffer)) (name (car target)) (kind (cdr target))
         (resolve (and (eq kind 'projection) (not (string-search "." name)))))
    (cl-labels
        ((deliver (value)
           (cond ((and resolve value)
                  (hottm-pg--eldoc-lookup (cons value 'projection) environment current callback))
                 (value (funcall callback value :thing (if (stringp kind)
                                                          (concat name " (expected)") name)))
                 ((stringp kind)
                  (hottm-pg--eldoc-lookup (cons name 'projection) environment current callback))
                 (t (funcall callback nil))))
         (result (reply)
           (cond ((stringp kind) (hottm-pg--eldoc-hole-type reply))
                 (resolve
                  (and reply (string-match "\\`Constant[ \t\n]+\\([^[:space:]]+\\)" reply)
                       (match-string 1 reply)))
                 ((and (eq kind 'projection)
                       (not (and reply (string-match-p "is a \\(?:primitive \\)?projection of" reply))))
                  nil)
                 (t (hottm-pg--eldoc-about-type reply)))))
      (if-let* ((hit (assoc target hottm-pg--eldoc-cache)))
          (deliver (cdr hit))
        (hottm-pg--eldoc-query
         (cond ((stringp kind) kind)
               (resolve (concat "Locate " name))
               (t (concat "About " name)))
         (lambda (reply)
           (when (funcall current)
             (with-current-buffer script
               (if (not (equal environment (hottm-pg--eldoc-environment)))
                   (hottm-pg-eldoc callback)
                 (let ((value (result reply)))
                   (push (cons target value) hottm-pg--eldoc-cache)
                   (when-let* ((tail (nthcdr 31 hottm-pg--eldoc-cache))) (setcdr tail nil))
                   (deliver value))))))))
      t)))

(defun hottm-pg-eldoc (callback &rest _ignored)
  "Ask the active Proof General process for ElDoc at point, asynchronously."
  (when (and (not hottm-pg--reading)
             (eq (current-buffer) (bound-and-true-p proof-script-buffer))
             (eq (bound-and-true-p coq-query-result-function) 'coq-pg-query-result)
             (proof-shell-live-buffer)
             (not (buffer-local-value 'hottm-pg--observer-failure proof-shell-buffer)))
    (let* ((script (current-buffer)) (pos (point)) (tick (buffer-chars-modified-tick))
           (proc (get-buffer-process proof-shell-buffer))
           (current (lambda ()
                      (and (eq script (window-buffer (selected-window)))
                           (eq script proof-script-buffer) (process-live-p proc)
                           (eq proc (get-buffer-process proof-shell-buffer))
                           (with-current-buffer script
                             (and (= pos (point)) (= tick (buffer-chars-modified-tick))))))))
      (if proof-shell-busy
          (progn
            (with-current-buffer proof-shell-buffer
              (setq hottm-pg--eldoc-deferred
                    (lambda ()
                      (when (funcall current)
                        (with-current-buffer script (hottm-pg-eldoc callback))))))
            t)
        (when-let* ((env (hottm-pg--eldoc-environment))
                    (target (save-excursion (hottm-pg--eldoc-target))))
          (hottm-pg--eldoc-lookup target env current callback))))))

(defun hottm-pg--setup-eldoc ()
  "Enable the live type provider in this Rocq script."
  (add-hook 'eldoc-documentation-functions #'hottm-pg-eldoc nil t)
  (when (eq eldoc-echo-area-use-multiline-p 'truncate-sym-name-if-fit)
    (setq-local eldoc-echo-area-use-multiline-p 3)))

(when hottm-pg-hints
  (condition-case problem
      (with-timeout (0.5 (error "Discovery initialization timed out"))
        (require 'hottm-pg-discovery
                 (expand-file-name "hottm-pg-discovery" (file-name-directory hottm-pg--dune-top))))
    (error (message "Discovery unavailable: %s" (error-message-string problem)))))

(declare-function embark-act "ext:embark" (&optional arg))
(with-eval-after-load 'coq-mode
  (when (locate-library "embark")
    (unless (fboundp 'embark-act) (autoload 'embark-act "embark" nil t))
    (keymap-set coq-mode-map "C-;" #'embark-act)))

(with-eval-after-load 'embark
  (when (featurep 'hottm-pg-discovery)
    (condition-case problem
        (require 'hottm-pg-embark
                 (expand-file-name "hottm-pg-embark" (file-name-directory hottm-pg--dune-top)))
      (error (message "Rocq Embark actions unavailable: %s" (error-message-string problem))))))

;;;; HoTTM vernacular, binders and constructor indentation

(defcustom hottm-pg-declarations '("Higher Inductive?" "Inductive?" "Higher Inductive" "Higher Definition" "Prod Inductive" "Trocq Map Definition" "Definition" "Inductive"
    "CoInductive" "Variant" "Record" "Structure" "Class" "Theorem" "Lemma" "Corollary"
    "Proposition" "Fact" "Remark" "Example" "Fixpoint" "CoFixpoint" "Let" "Let Fixpoint"
    "Let CoFixpoint" "Instance" "Axiom" "Parameter" "Conjecture" "Module" "Module Type"
    "Module Import" "Module Export")
  "Commands immediately followed by a declaration name."
  :type '(repeat string))

(defcustom hottm-pg-commands '("Derive Predicates" "Derive Completions" "Derive Admissibilities"
    "Trocq Map" "Trocq Use" "Trocq Weakenings" "Trocq RelatedWith" "Trocq Derive" "Trocq Derive Equiv"
    "Trocq Derive Symmetry" "Trocq Derive Injections" "Trocq Coercion" "Trocq Usage"
    "Trocq Print Graph" "Trocq Print Translations" "Trocq Register Funext"
    "Trocq Register RelationPaths" "Trocq Check Isolation")
  "Additional vernacular command phrases."
  :type '(repeat string))

(defcustom hottm-pg-modifiers '("Univalence")
  "HoTTM vernacular prefixes, such as Univalence."
  :type '(repeat string))

(defcustom hottm-pg-types '("HProp" "HSet" "PropTrunc" "SetTrunc" "SetQuotient"
                            "FreeEqualityGroupoid" "FrEqGrpd"
                            "FreeEqualityGroupoidRel" "FrEqGrpdRel")
  "Type-like identifiers to display like Type."
  :type '(repeat string))

(defcustom hottm-pg-tactics '("eq_elim?" "eq_elim" "pathelim" "sig_eq_elim" "trocq" "trocq?" "trocq_path" "trocq_relation"
    "mynorm" "myunfold" "ua" "cancel" "construct")
  "Tactics to recognize in tactic position."
  :type '(repeat string))

(defcustom hottm-pg-binders '("∏" "∑")
  "Mathematical symbols to display like the forall binder."
  :type '(repeat string))

(defcustom hottm-pg-declaration-weight nil
  "Face weight at declaration sites, or nil to disable."
  :type '(choice (const nil) symbol))

(defvar-local hottm-pg--syntax-forms nil)
(defvar-local hottm-pg--syntax-heads nil)
(defvar-local hottm-pg--syntax-prefixes nil)
(defvar-local hottm-pg--syntax-tactic-regexp nil)
(defvar-local hottm-pg--syntax-keywords nil)
(defvar font-lock-beg)
(defvar font-lock-end)
(defvar coq-id-shy)
(defvar smie-indent-functions)
(declare-function coq-find-real-start "coq-indent" ())
(declare-function coq-smie-search-token-backward "coq-smie" (tokens &optional end ignore-between))
(declare-function coq-smie-is-tactic "coq-smie" ())
(declare-function coq-smie-backward-token "coq-smie" ())

(defun hottm-pg--syntax-after-prefixes (&optional limit)
  "Move from the start of the current command past prefixes and attributes."
  (coq-find-real-start)
  (while (and (< (point) (or limit (point-max)))
              (cond
               ((looking-at hottm-pg--syntax-prefixes) (goto-char (match-end 0)))
               ((looking-at "#\\[")
                (when-let* ((end (ignore-errors (scan-sexps (1+ (point)) 1))))
                  (goto-char end)))))
    (forward-comment (point-max)))
  (point))

(defun hottm-pg--syntax-consume (token)
  "Consume TOKEN after any intervening Rocq comments or whitespace."
  (forward-comment (point-max))
  (when (looking-at (if (equal token "?") "\\?" (concat (regexp-quote token) "\\_>")))
    (goto-char (match-end 0))))

(defun hottm-pg--syntax-heading-at-point ()
  "Return match data for the command phrase and optional declaration name."
  (when (looking-at hottm-pg--syntax-heads)
    (let ((start (point)) (after (match-end 0))
          (forms (cdr (assoc (match-string-no-properties 0) hottm-pg--syntax-forms))))
      (catch 'heading
        (dolist (form forms)
          (goto-char after)
          (when (cl-every #'hottm-pg--syntax-consume (cdr form))
            (let ((end (point)) name name-end)
              (when (eq (car form) 'declaration)
                (forward-comment (point-max))
                (when (looking-at coq-id-shy)
                  (setq name (point) name-end (match-end 0))))
              (throw 'heading (list start (or name-end end) start end name name-end)))))))))

(defun hottm-pg--syntax-match-heading (limit)
  (let ((case-fold-search nil))
    (catch 'found
      (while (re-search-forward hottm-pg--syntax-heads limit t)
        (let* ((start (match-beginning 0))
               (bounds (save-excursion
                         (goto-char start)
                         (when (and (not (nth 8 (syntax-ppss)))
                                    (= start (hottm-pg--syntax-after-prefixes start)))
                           (hottm-pg--syntax-heading-at-point)))))
          (when (and bounds (<= (cadr bounds) limit))
            (goto-char (cadr bounds))
            (set-match-data bounds)
            (throw 'found t))))
      nil)))

(defun hottm-pg--syntax-extend-heading ()
  "Extend partial fontification of a multiline heading to its name."
  (let ((old-beg font-lock-beg) (old-end font-lock-end) (case-fold-search nil))
    (save-excursion
      (save-match-data
        (dolist (pos (list old-beg old-end))
          (goto-char pos)
          (hottm-pg--syntax-after-prefixes)
          (when-let* ((bounds (hottm-pg--syntax-heading-at-point)))
            (when (<= (car bounds) pos (cadr bounds))
              (setq font-lock-beg (min font-lock-beg (car bounds))
                    font-lock-end (max font-lock-end (cadr bounds))))))))
    (or (< font-lock-beg old-beg) (> font-lock-end old-end))))

(defun hottm-pg--syntax-match-tactic (limit)
  (let ((case-fold-search nil))
    (catch 'found
      (while (re-search-forward hottm-pg--syntax-tactic-regexp limit t)
        (when (save-match-data
                (save-excursion
                  (goto-char (match-beginning 0))
                  (and (not (nth 8 (syntax-ppss)))
                       (coq-smie-is-tactic)
                       (or (= (point) (save-excursion (coq-find-real-start)))
                           (let ((token (coq-smie-backward-token)))
                             (or (member token '("; tactic" "|" "["))
                                 (looking-at-p (rx (or "try" "repeat" "now" "progress" "once")
                                                   symbol-end))))))))
          (throw 'found t)))
      nil)))

(defun hottm-pg--syntax-higher-groups-p ()
  "Recognize a top-level group separator before the end of this sentence."
  (save-excursion
    (catch 'group
      (while (re-search-forward (rx (or ";" (seq "." (or space buffer-end)))) nil t)
        (let* ((start (match-beginning 0))
               (state (save-excursion (syntax-ppss start))))
          (when (and (zerop (car state)) (not (nth 8 state))
                     (not (eq (char-before start) ?.)))
            (throw 'group (eq (char-after start) ?\;)))))
      nil)))

(defun hottm-pg--syntax-field-column ()
  "Indent top-level fields and alternatives from the declaration heading."
  (let ((here (point)))
    (save-excursion
      (hottm-pg--syntax-after-prefixes)
      (let ((column (current-indentation)))
        (when (and (< (point) here)
                   (or (and (or (hottm-pg--syntax-consume "Higher")
                                (hottm-pg--syntax-consume "Prod"))
                            (hottm-pg--syntax-consume "Inductive"))
                       (hottm-pg--syntax-consume "Structure")
                       (and (hottm-pg--syntax-consume "Inductive")
                            (or (hottm-pg--syntax-consume "?")
                                ;; Leave ordinary bars and matches to PG.
                                (hottm-pg--syntax-higher-groups-p))))
                   (re-search-forward ":=" here t))
          (+ column 2))))))

(defun hottm-pg--syntax-ordinary-bar ()
  "Align later constructors when the first bar is inline after an inductive :=."
  (let ((start (save-excursion (hottm-pg--syntax-after-prefixes))))
    (when (and (save-excursion
                 (goto-char start)
                 (looking-at (rx (or "CoInductive" "Inductive" "Variant") symbol-end)))
               (equal ":=" (coq-smie-search-token-backward
                            '(":=" "with" "match" ".") start '(("match" . "end"))))
               (> (point) (save-excursion (back-to-indentation) (point))))
      (forward-char 2)
      (let ((eol (line-end-position)))
        (forward-comment (point-max))
        (when (and (<= (point) eol) (eq (char-after) ?|))
          (current-column))))))

(defun hottm-pg--syntax-indent ()
  "Align HoTTM fields and ordinary inline constructor bars."
  (save-excursion
    (save-match-data
      (when (and (= (point) (save-excursion (back-to-indentation) (point)))
                 (not (nth 8 (syntax-ppss))) (not (nth 1 (syntax-ppss))))
        (let ((case-fold-search nil))
          (or (hottm-pg--syntax-field-column)
              (and (eq (char-after) ?|)
                   (not (memq (char-after (1+ (point))) '(?| ?- ?\])))
                   (hottm-pg--syntax-ordinary-bar))))))))

(defun hottm-pg-setup-syntax ()
  "Refresh HoTTM font lock and constructor indentation in this Coq buffer."
  (interactive)
  (when (derived-mode-p 'coq-mode)
    (font-lock-remove-keywords nil (cons '(hottm-pg--syntax-match-heading (1 'font-lock-keyword-face keep))
                                         hottm-pg--syntax-keywords))
    (setq hottm-pg--syntax-forms nil)
    (dolist (group `((declaration . ,hottm-pg-declarations)
                     (command . ,hottm-pg-commands) (modifier . ,hottm-pg-modifiers)))
      (dolist (phrase (cdr group))
        (let* ((tokens (split-string (string-replace "?" " ?" phrase) nil t))
               (entry (cons (car group) (cdr tokens))))
          (push entry (alist-get (car tokens) hottm-pg--syntax-forms nil nil #'equal)))))
    (dolist (head hottm-pg--syntax-forms)
      (setcdr head (cl-stable-sort (cdr head) #'> :key #'length)))
    (setq hottm-pg--syntax-heads (regexp-opt (mapcar #'car hottm-pg--syntax-forms) 'symbols)
          hottm-pg--syntax-prefixes
          (regexp-opt (append hottm-pg-modifiers
                              '("Local" "Global" "Polymorphic" "Monomorphic" "Cumulative"
                                "NonCumulative" "Private" "Program" "Canonical" "Time" "Fail" "Succeed"))
                      'symbols))
    (let* ((queries (cl-remove-if-not (lambda (word) (string-suffix-p "?" word))
                                      hottm-pg-tactics))
           (words (cl-set-difference hottm-pg-tactics queries :test #'equal))
           (stems (mapcar (lambda (q) (substring q 0 -1)) queries)))
      (setq hottm-pg--syntax-tactic-regexp
            (mapconcat #'identity
                       (delq nil (list (and stems (concat (regexp-opt stems 'symbols) "\\?"))
                                       (and words (regexp-opt words 'symbols))))
                       "\\|")))
    (setq hottm-pg--syntax-keywords
          (delq nil
                (list (when (and hottm-pg--syntax-forms hottm-pg-declaration-weight)
                        '(hottm-pg--syntax-match-heading (2 (list :weight hottm-pg-declaration-weight) prepend t)))
                      (when hottm-pg-types
                        (cons (regexp-opt hottm-pg-types 'symbols) 'font-lock-type-face))
                      (when hottm-pg-binders
                        (list (regexp-opt hottm-pg-binders) '(0 'coq-symbol-binder-face keep)))
                      (when hottm-pg-tactics
                        '(hottm-pg--syntax-match-tactic (0 'proof-tactics-name-face keep))))))
    ;; A compound command can contain a word PG would color as a name.
    ;; Install its keyword face first and the weight-only name overlay last.
    (when hottm-pg--syntax-forms
      (font-lock-add-keywords nil '((hottm-pg--syntax-match-heading (1 'font-lock-keyword-face keep)))))
    (font-lock-add-keywords nil hottm-pg--syntax-keywords 'append)
    (add-hook 'font-lock-extend-region-functions #'hottm-pg--syntax-extend-heading nil t)
    (add-hook 'smie-indent-functions #'hottm-pg--syntax-indent nil t)
    (font-lock-flush)))

;;;; Proof General integration

(add-to-list 'major-mode-remap-defaults '(coq-mode . hottm-pg--enter-mode))
(add-hook 'proof-ready-for-assistant-hook #'hottm-pg--ensure-environment -90)
(add-hook 'coq-mode-hook #'hottm-pg--ensure-environment -90)
(add-hook 'coq-mode-hook #'hottm-pg--setup 20)
(with-eval-after-load 'coq-mode
  (define-key coq-mode-map [remap coq-Compile] #'hottm-pg-compile))
(with-eval-after-load 'coq
  (add-hook 'proof-shell-init-hook #'hottm-pg--init-shell)
  (add-hook 'proof-shell-before-process-hook #'hottm-pg--prepare-shell 30)
  (add-hook 'scomint-mode-hook #'hottm-pg--shell-setup))

(provide 'hottm-pg)
;;; hottm-pg.el ends here
