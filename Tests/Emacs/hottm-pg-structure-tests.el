;;; hottm-pg-structure-tests.el --- Structure regressions  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

(defvar proof-query-file-save-when-activating-scripting)
(defvar proof-script-buffer)
(defvar proof-shell-last-output)
(defvar proof-shell-buffer)
(defvar proof-response-buffer)
(defvar proof-goals-buffer)
(defvar coq-use-project-file)
(defvar coq-compile-before-require)
(defvar coq-prog-args)
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-unprocessed-begin "proof-script" ())
(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function proof-shell-exit "proof-shell" (&optional dont-ask))
(declare-function proof-shell-live-buffer "proof-shell" ())


(defun hottm-pg-structure-test--process ()
  (goto-char (point-max))
  (proof-assert-until-point)
  (proof-shell-wait nil 40)
  (ert-info ((or proof-shell-last-output "No prover output"))
    (should (= (proof-unprocessed-begin) (1- (point-max))))))

(defun hottm-pg-structure-test--output ()
  (mapcar (lambda (buffer)
            (when (buffer-live-p buffer)
              (with-current-buffer buffer (buffer-string))))
          (list proof-goals-buffer proof-response-buffer)))

(defun hottm-pg-structure-test--insert (choice expected &optional absent explicit)
  ;; Only the minibuffer choice is supplied by the test.  All queries go
  ;; through the active PG process, including those made with an open goal.
  (let* ((start (point))
         (boundary (proof-unprocessed-begin))
         (session (hottm-pg--session))
         (goals (hottm-pg--query session "Show"))
         (evars (hottm-pg--query session "Show Existentials" t))
         (windows (window-list))
         (focus (selected-window))
         (output (hottm-pg-structure-test--output))
         (completion-called nil)
         (completing-read-function
          (lambda (_prompt candidates &rest _)
            (setq completion-called t)
            (if explicit (should-not (test-completion choice candidates))
              (should (test-completion choice candidates)))
            (dolist (name absent) (should-not (test-completion name candidates)))
            choice)))
    (call-interactively #'hottm-pg-insert-structure)
    (should completion-called)
    (should (equal expected (buffer-substring-no-properties start (point))))
    (should (equal windows (window-list)))
    (should (eq focus (selected-window)))
    (should (equal output (hottm-pg-structure-test--output)))
    (should (= boundary (proof-unprocessed-begin)))
    (should (equal session (hottm-pg--session)))
    (should (equal goals (hottm-pg--query session "Show")))
    (should (equal evars (hottm-pg--query session "Show Existentials" t)))))

(ert-deftest hottm-pg-insert-structure-ordinary-rocq ()
  (skip-unless (and noninteractive (executable-find "rocq")))
  (let* ((dir (make-temp-file "pg-structures-" t))
         (lib (expand-file-name "Fields.v" dir))
         (source (expand-file-name "Client.v" dir))
         (proof-query-file-save-when-activating-scripting nil))
    (unwind-protect
        (progn
          (with-temp-file lib
            (insert "Module Left.\nRecord Box (A : Type) := pack { item : A; carrier : Type; member : carrier; derived := item }.\nEnd Left.\n"
                    "Module Right.\nInductive Box {A : Type} := pack { item : A; flag : bool }.\nEnd Right.\n"))
          (with-temp-file source
            (insert "From Lib Require Import Fields.\n"
                    "Record Anonymous := { visible : nat; _ : bool }.\n"
                    "Class SingleMethod (A : Type) := method : A.\n"
                    "Inductive Ordinary := ordinary : nat -> Ordinary.\n"
                    "Module Flags. #[projections(primitive)] Class Pair (A : Type) := { data : A; agrees : data = data }. End Flags.\n"
                    "Goal Left.Box nat.\nProof.\n"))
          (find-file source)
          (let ((default-directory (file-name-as-directory dir)))
            (should (zerop (process-file "rocq" nil nil nil "c" "-q" "-Q" "." "Lib" "Fields.v"))))
          (setq-local coq-use-project-file nil coq-compile-before-require nil
                      coq-prog-args (list "-Q" dir "Lib") indent-tabs-mode nil)
          (hottm-pg-structure-test--process)
          (save-excursion
            (goto-char (point-min))
            (should-error (hottm-pg-insert-structure) :type 'user-error))
          (let ((p (point)) (tick (buffer-chars-modified-tick))
                (completing-read-function (lambda (&rest _) "Ordinary")))
            (should-error (call-interactively #'hottm-pg-insert-structure) :type 'user-error)
            (let ((completing-read-function (lambda (&rest _) (signal 'quit nil))))
              (should (eq (condition-case nil (hottm-pg-insert-structure) (quit 'cancelled)) 'cancelled)))
            (should (= p (point)))
            (should (= tick (buffer-chars-modified-tick))))
          (insert "  refine ")
          (hottm-pg-structure-test--insert
           "Left.Box" "{| Left.item := _;\n            Left.carrier := _;\n            Left.member := _ |}"
           '("Ordinary" "Anonymous" "SingleMethod" "Fresh"))
          (insert ".\nUnshelve. all: first [exact O | exact nat].\nDefined.\n"
                  "Set Search Output Name Only.\n"
                  "Record Fresh := { fresh : nat }.\n"
                  "Goal @Right.Box nat.\nProof.\n")
          (hottm-pg-structure-test--process)
          (hottm-pg-structure-test--insert "Right.Box" "{| Right.item := _;\n   Right.flag := _ |}")
          (save-excursion (search-backward "{|") (insert "refine "))
          (insert ".\n- exact O.\n- exact true.\nDefined.\nGoal Fresh.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine ")
          (hottm-pg-structure-test--insert "Fresh" "{| fresh := _ |}")
          (insert ".\nexact O.\nDefined.\n")
          (insert "Import Fields.Left.\nSet Printing All.\n"
                  "Goal forall (Box item carrier member : nat), Fields.Left.Box nat.\n"
                  "intros Box item carrier member.\n")
          (hottm-pg-structure-test--process)
          (insert "refine ")
          (hottm-pg-structure-test--insert
           "Box" "{| Left.item := _;\n          Left.carrier := _;\n          Left.member := _ |}")
          (insert ".\nUnshelve. all: first [exact O | exact nat].\nDefined.\n"
                  "Add Search Blacklist \"Right\".\nGoal @Right.Box nat.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine ")
          (hottm-pg-structure-test--insert
           "Lib.Fields.Right.Box" "{| Right.item := _;\n          Right.flag := _ |}" '("Right.Box") t)
          (insert ".\n- exact O.\n- exact true.\nDefined.\nGoal Flags.Pair nat.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine ")
          (hottm-pg-structure-test--insert "Flags.Pair" "{| Flags.data := _;\n          Flags.agrees := _ |}")
          (insert ".\nUnshelve. all: first [exact O | reflexivity].\nDefined.\n")
          (hottm-pg-structure-test--process))
      (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
      (when-let* ((buf (find-buffer-visiting source)))
        (with-current-buffer buf (set-buffer-modified-p nil))
        (kill-buffer buf))
      (delete-directory dir t))))

(ert-deftest hottm-pg-insert-structure-hottm ()
  "Run in a built HoTTM checkout under nix develop."
  (let* ((root (locate-dominating-file default-directory "Foundation/Relation.v"))
         (client (and root (expand-file-name "Tests/Integration/LivePredicates.v" root))))
    (skip-unless (and noninteractive client (file-readable-p client) (executable-find "rocq")))
    ;; Use the Dune toplevel of the stock client.  All additions live only
    ;; in the test buffer, after PG has activated the unmodified file.
    (unwind-protect
        (progn
          (find-file client)
          (setq-local indent-tabs-mode nil)
          (hottm-pg-structure-test--process)
          (insert "Prod Inductive ReflexiveRelation := { type : Type; relation : Relation type type;"
                  " witness : ∏ x : type, relation x x }.\nGoal ReflexiveRelation.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine '(")
          (let ((start (point)))
            (hottm-pg-structure-test--insert
             "ReflexiveRelation"
             "{| ReflexiveRelation.type := _;\n            ReflexiveRelation.relation := _;\n            ReflexiveRelation.witness := _ |}")
            (save-excursion
              (goto-char start)
              (search-forward "type := _") (delete-char -1) (insert "One")
              (search-forward "relation := _") (delete-char -1) (insert "@eq One")))
          (insert ").\nexact (fun x => refl x).\nDefined.\nGoal Asymmetric_Relation.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine '(")
          (let ((start (point)))
            (hottm-pg-structure-test--insert
             "Asymmetric_Relation"
             "{| Asymmetric_Relation.type := _;\n            Asymmetric_Relation.relation := _;\n            Asymmetric_Relation.asymmetricity := _ |}")
            (save-excursion
              (goto-char start)
              (search-forward "type := _") (delete-char -1) (insert "One")
              (search-forward "relation := _") (delete-char -1) (insert "(fun _ _ => Zero)")))
          (insert ").\nexact (fun x y p q => p).\nDefined.\n")
          (hottm-pg-structure-test--process))
      (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
      (when-let* ((buf (find-buffer-visiting client)))
        (with-current-buffer buf (set-buffer-modified-p nil))
        (kill-buffer buf)))))

(provide 'hottm-pg-structure-tests)
;;; hottm-pg-structure-tests.el ends here
