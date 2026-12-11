;;; hottm-pg-documentation-tests.el --- Documentation regressions  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

(defvar proof-script-buffer)
(defvar proof-shell-buffer)
(defvar hottm-pg-doc-test--evaluated nil)
(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function proof-shell-exit "proof-shell" (&optional dont-ask))
(declare-function proof-shell-live-buffer "proof-shell" ())
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-unprocessed-begin "proof-script" ())
(declare-function coq-id-at-point "coq-queries" ())

(defun hottm-pg-doc-test--contents (file)
  (with-temp-buffer (insert-file-contents file) (buffer-string)))

(ert-deftest hottm-pg-doc-dune-source-in-an-external-build-directory ()
  (let* ((dir (make-temp-file "rocq-doc-dune" t))
         (root (expand-file-name "project/" dir))
         (build (expand-file-name "cache/build" dir))
         (object (expand-file-name "default/Theory/Lib.vo" build))
         (source (expand-file-name "Theory/Lib.v" root)))
    (unwind-protect
        (progn
          (make-directory (file-name-directory source) t)
          (make-directory (file-name-directory object) t)
          (dolist (file (list (expand-file-name "dune-project" root) source object
                              (concat (file-name-sans-extension object) ".v")))
            (write-region "" nil file nil 'silent))
          (with-temp-buffer
            (setq buffer-file-name (expand-file-name "Client.v" root))
            (let ((proof-script-buffer (current-buffer)))
              (with-temp-buffer
                (let ((proof-shell-buffer (current-buffer))
                      (process-environment (copy-sequence process-environment)))
                  (setenv "DUNE_BUILD_DIR" build)
                  (cl-letf (((symbol-function 'hottm-pg--query)
                             (lambda (&rest _) (concat "Demo.Lib has been loaded from file\n" object))))
                    (should (file-equal-p source (hottm-pg--library-file nil "Demo.Lib")))))))))
      (delete-directory dir t))))

(ert-deftest hottm-pg-doc-registry-errors-preserve-the-file ()
  (let ((file (make-temp-file "rocq-doc-data"))
        (hottm-pg-doc-test--evaluated nil)
        (entry '("Demo.Lib.x" (:source "Lib.v") "Original")))
    (unwind-protect
        (dolist (bad '("(\"Demo.Lib.x\" (:source \"Lib.v\"))" ; duplicate
                       "(\"Bare\" (:source \"Lib.v\"))"
                       "(\"Demo.Lib.y\" (:source \"../Lib.v\"))"
                       "(\"Demo.Lib.y\" (:source \"Lib.v\") (:url 42))"
                       "(\"Demo.Lib.y\" (:source \"Lib.v\") (:file \"a\" \"b\" \"c\"))"
                       "(\"Demo.Lib.y\" (:source \"Lib.v\")"
                       "(\"Demo.Lib.y\" (:source \"Lib.v\") \"unterminated"
                       "(setq hottm-pg-doc-test--evaluated t)"
                       "#.(setq hottm-pg-doc-test--evaluated t)"
                       "#1=(#1#)"
                       "#(\"text with properties\" 0 4 (face bold))"))
          (let ((original (concat ";; -*- eval: (setq hottm-pg-doc-test--evaluated t) -*-\n"
                                  (prin1-to-string entry) "\n" bad "\n")))
            (with-temp-file file (insert original))
            (let ((err (should-error (hottm-pg--save-entry file (butlast entry) entry)
                                     :type 'user-error)))
              (should (string-search (concat file ", line ") (error-message-string err))))
            (should (equal (hottm-pg-doc-test--contents file) original))
            (should-not hottm-pg-doc-test--evaluated)))
      (delete-file file))))

(ert-deftest hottm-pg-doc-edits-preserve-other-entries-and-detect-conflicts ()
  (let* ((file (make-temp-file "rocq-doc-data"))
         (old '("Demo.Lib.x" (:source "Lib.v") "First"))
         (new '("Demo.Lib.x" (:source "Lib.v") "Second"))
         (other ";; Notes from a manual edit.\n(\"Demo.Lib.other\"   (:source \"Lib.v\") \"λ\")\n"))
    (unwind-protect
        (progn
          (hottm-pg--save-entry file old nil)
          (write-region other nil file t 'silent)
          (hottm-pg--save-entry file new old)
          (let ((saved (hottm-pg-doc-test--contents file)))
            (should (string-suffix-p other saved))
            (should-error (hottm-pg--save-entry file old old) :type 'user-error)
            (let ((buffer (find-file-noselect file)))
              (unwind-protect
                  (with-current-buffer buffer
                    (hottm-pg--save-entry file old new)
                    (should (equal (buffer-string) (hottm-pg-doc-test--contents file)))
                    (hottm-pg--save-entry file new old)
                    (should (equal (buffer-string) saved))
                    (should-not (buffer-modified-p))
                    (should (verify-visited-file-modtime buffer))
                    (goto-char (point-max)) (insert "; pending manual edit\n")
                    (should-error (hottm-pg--save-entry file old new) :type 'user-error))
                (with-current-buffer buffer (set-buffer-modified-p nil))
                (kill-buffer buffer)))
            (should (equal saved (hottm-pg-doc-test--contents file)))))
      (delete-file file))))

(defvar coq-prog-name)
(defvar coq-use-project-file)
(defvar coq-compile-before-require)
(defvar proof-query-file-save-when-activating-scripting)

(defun hottm-pg-doc-test--client (root library)
  (make-directory (expand-file-name "theories" root) t)
  (with-temp-file (expand-file-name "_RocqProject" root)
    (insert "-Q \"" library "\" Demo\n-arg -noinit\n"))
  (let ((file (expand-file-name "theories/Client.v" root)))
    (with-temp-file file
      (insert "From Demo Require Import Lib.\nDefinition localItem := item.\n"
              "Check item.\nCheck Lib.item.\nCheck Demo.Lib.item.\nCheck localItem.\n"))
    (find-file file)
    (goto-char (point-max))
    (proof-assert-until-point)
    (proof-shell-wait nil 15)
    (should (= (proof-unprocessed-begin) (1- (point-max))))))

(defun hottm-pg-doc-test--edit (name expected answer)
  "Run the interactive editor, checking the initial minibuffer contents."
  (goto-char (point-min))
  (search-forward (concat "Check " name "."))
  (backward-char 2)
  (should (equal name (coq-id-at-point)))
  (let (prompted)
    (cl-letf (((symbol-function 'read-string)
               (lambda (prompt &optional initial &rest _)
                 (setq prompted t)
                 (should (string-search (if (equal name "localItem")
                                            "Demo.Client.localItem" "Demo.Lib.item") prompt))
                 (should (equal expected initial))
                 (if (eq answer 'quit) (signal 'quit nil) answer))))
      (call-interactively #'hottm-pg-edit-documentation))
    (should prompted)))

(ert-deftest hottm-pg-doc-live-declaration-workflow ()
  ;; Use a disposable batch Emacs and real PG processes for the integration test.
  (skip-unless (and noninteractive (executable-find "rocq")))
  (let* ((dir (make-temp-file "rocq-doc-projects" t))
         (a (expand-file-name "alpha" dir)) (b (expand-file-name "beta" dir))
         (client (expand-file-name "consumer" dir))
         (reg-a (expand-file-name hottm-pg--documentation-file a))
         (reg-b (expand-file-name hottm-pg--documentation-file b))
         (refs "\"Revised λ paragraph.\"\n(:file \"notes.txt\" \"Project notes\")\n(:url \"https://rocq-prover.org/\")")
         (coq-prog-name "rocq") (coq-use-project-file t) (coq-compile-before-require nil)
         (proof-query-file-save-when-activating-scripting nil))
    (unwind-protect
        (progn
          (dolist (root (list a b))
            (let ((default-directory root)
                  (theories (expand-file-name "theories" root)))
              (make-directory theories t)
              (with-temp-file (expand-file-name "Lib.v" theories) (insert "Axiom item : Type.\n"))
              (with-temp-file (expand-file-name "notes.txt" root) (insert "Local notes\n"))
              (should (zerop (process-file "rocq" nil nil nil "compile" "-noinit"
                                           "-Q" "theories" "Demo" "theories/Lib.v")))))
          (hottm-pg-doc-test--client a (expand-file-name "theories" a))
          (should (eq (condition-case nil (hottm-pg-doc-test--edit "item" "" 'quit)
                        (quit 'cancelled)) 'cancelled))
          (should-not (file-exists-p reg-a))
          (hottm-pg-doc-test--edit "item" "" "First paragraph.")
          (hottm-pg-describe "item")
          (with-current-buffer "*Rocq Help*" (should (search-forward "First paragraph." nil t)))
          (hottm-pg-doc-test--edit "Demo.Lib.item" "\"First paragraph.\"" refs)
          (hottm-pg-doc-test--edit "Lib.item" refs refs)
          (with-current-buffer "*Rocq Help*"
            (revert-buffer nil t)
            (should (search-forward "Revised λ paragraph." nil t))
            (save-window-excursion
              (button-activate (next-button (point)))
              (should (file-equal-p buffer-file-name (expand-file-name "notes.txt" a))))
            (search-forward "Project notes")
            (let (followed)
              (cl-letf (((symbol-function 'browse-url) (lambda (url) (setq followed url))))
                (button-activate (next-button (point)))
                (should (equal followed "https://rocq-prover.org/")))))
          (let ((before (hottm-pg-doc-test--contents reg-a)))
            (should (eq (condition-case nil (hottm-pg-doc-test--edit "item" refs 'quit)
                          (quit 'cancelled)) 'cancelled))
            (should-error (hottm-pg-doc-test--edit "item" refs "(:file") :type 'user-error)
            (should (equal before (hottm-pg-doc-test--contents reg-a))))
          (hottm-pg-doc-test--edit "localItem" "" "Declared in this script.")
          (with-temp-buffer
            (should (equal (cadar (hottm-pg--registry-entry reg-a "Demo.Client.localItem"))
                           '(:source "theories/Client.v"))))
          (let ((saved (hottm-pg-doc-test--contents reg-a))
                (page (with-current-buffer "*Rocq Help*" (buffer-string)))
                (source (expand-file-name "theories/Lib.v" a)))
            (save-excursion
              (goto-char (point-max))
              (let ((start (point)))
                (insert "Check MissingDeclaration.\n") (backward-char 3)
                (should-error (hottm-pg-edit-documentation) :type 'user-error)
                (delete-region start (point-max))
                (set-buffer-modified-p nil)))
            (rename-file source (concat source ".away"))
            (unwind-protect
                (should-error (hottm-pg-doc-test--edit "item" refs 'unused) :type 'user-error)
              (rename-file (concat source ".away") source))
            (should (equal saved (hottm-pg-doc-test--contents reg-a)))
            (write-region "(" nil reg-a t 'silent)
            (should-error (hottm-pg-describe "item") :type 'user-error)
            (should (equal page (with-current-buffer "*Rocq Help*" (buffer-string))))
            (with-temp-file reg-a
              (insert (string-replace "Revised λ paragraph." "A manual revision." saved)))
            (hottm-pg-describe "item")
            (with-current-buffer "*Rocq Help*" (should (search-forward "A manual revision." nil t)))
            (with-temp-file reg-a (insert saved)))
          (proof-shell-exit t)
          (hottm-pg-doc-test--client b (expand-file-name "theories" b))
          (hottm-pg-describe "Demo.Lib.item")
          (with-current-buffer "*Rocq Help*" (should-not (search-forward "Revised λ" nil t)))
          (hottm-pg-doc-test--edit "item" "" "Beta only.")
          (hottm-pg-describe "item")
          (with-current-buffer "*Rocq Help*" (should (search-forward "Beta only." nil t)))
          (let ((before (hottm-pg-doc-test--contents reg-b)))
            (proof-shell-exit t)
            (hottm-pg-doc-test--client client (expand-file-name "theories" a))
            (with-current-buffer (find-buffer-visiting (expand-file-name "theories/Client.v" b))
              (should-error (hottm-pg-doc-test--edit "item" "" 'unused) :type 'user-error)
              (should-error (hottm-pg-describe "item") :type 'user-error))
            (hottm-pg-doc-test--edit "item" refs "Edited from a consumer.")
            (should-not (file-exists-p (expand-file-name hottm-pg--documentation-file client)))
            (should (equal before (hottm-pg-doc-test--contents reg-b)))
            (with-temp-buffer
              (should (equal (car (hottm-pg--registry-entry reg-a "Demo.Lib.item"))
                             '("Demo.Lib.item" (:source "theories/Lib.v") "Edited from a consumer."))))))
      (when (and (bound-and-true-p proof-shell-buffer) (proof-shell-live-buffer))
        (proof-shell-exit t))
      (dolist (buffer (buffer-list))
        (when-let* ((file (buffer-local-value 'buffer-file-name buffer))
                    ((file-in-directory-p file dir)))
          (kill-buffer buffer)))
      (delete-directory dir t))))

(provide 'hottm-pg-documentation-tests)
;;; hottm-pg-documentation-tests.el ends here
