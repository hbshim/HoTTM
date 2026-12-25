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
            (insert "Module Left.\nRecord Box (A : Type) := pack { item : A; carrier : Type; member : carrier; derived := item }.\nDefinition literal {A} (_ : Box A) : nat := 0.\nEnd Left.\n"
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
          (let ((names (hottm-pg--discover 'hottm-pg-name))
                (query (hottm-pg--query (hottm-pg--session) "Print Structure Fresh.Wrapped.Wrapped")))
            (dolist (name '("Fresh.Tree.children" "Fresh.Tree.Tree_rect" "Fresh.Tree.pred"
                            "Fresh.Wrapped.slot" "Fresh.Wrapped.base" "Fresh.Wrapped.pred"))
              (should (gethash name names)))
            (should (string-search "Fields ( slot; tag )" query))
            (should (string-search "Parent base (coercion)" query)))
          ;; The completed declaration is sent through the same live process.
          (insert "Prod Inductive TestParent := base : Type; value : base; law : value = value.\n")
          (hottm-pg-structure-test--process)
          (let ((boundary (proof-unprocessed-begin)) (session (hottm-pg--session))
                (focus (selected-window)))
            (should (gethash "Print Structure" (hottm-pg--discover 'hottm-pg-command)))
            (insert "Prod Inductive TestChild := parent ( carrier ::= base; x := va ) :> TestParent;"
                    " fixed : x = value.\n")
            (search-backward "va )") (forward-char 2)
            (let* ((this-command 'completion-at-point)
                   (capf (hottm-pg-completion-at-point)))
              (should (test-completion "value" (nth 2 capf)))
              (should (test-completion "law" (nth 2 capf)))
              (should-not (test-completion "base" (nth 2 capf)))
              (completion--replace (nth 0 capf) (nth 1 capf) "value"))
            (let ((current-prefix-arg '(4)))
              (call-interactively #'hottm-pg-insert-structure))
            (should (looking-back "( carrier ::= base; x := value; law" boundary))
            (let ((tick (buffer-chars-modified-tick)))
              (hottm-pg-insert-structure t)
              (should (= tick (buffer-chars-modified-tick))))
            (should (equal session (hottm-pg--session)))
            (should (= boundary (proof-unprocessed-begin)))
            (should (eq focus (selected-window)))
            (hottm-pg-structure-test--process)
            (let ((query (hottm-pg--query (hottm-pg--session) "Print Structure TestChild")))
              (should (string-search "Field carrier from TestParent.base" query))
              (should (string-search "Predicate TestChild.carrier_pred" query))
              (should (string-search "Parent parent (coercion)" query))
              (should (string-search "Fields ( carrier; value; law; fixed )" query)))
            (let* ((session (hottm-pg--session))
                   (about (hottm-pg--query session "About TestChild.parent"))
                   (printed (hottm-pg--query session "Print TestChild.TestChild")))
              (should (gethash "TestChild.parent" (hottm-pg--discover 'hottm-pg-name)))
              (should (string-search "is a reversible coercion" about))
              (should (string-search "is transparent" about))
              (should-not (string-search "projection of" about))
              (should-not (string-search "let parent" printed))
              (should-not (string-search "Arguments TestChild.parent" printed)))
            ;; Each list consumes its own sources. A public rename can
            ;; join a previous field, and an unchanged law can join too.
            (insert "Prod Inductive TestPeer := base : Type; item : base;"
                    " law : item = item; trace : law = law.\n")
            (hottm-pg-structure-test--process)
            (let ((start (proof-unprocessed-begin)))
              (insert "Prod Inductive TestShared := l ( base; value; law ) :> TestParent;"
                      " r ( base; value ::= it ) :> TestPeer.\n")
              (search-backward "it )") (forward-char 2)
              (let* ((this-command 'completion-at-point)
                     (capf (hottm-pg-completion-at-point)))
                (should (test-completion "item" (nth 2 capf)))
                (should (test-completion "law" (nth 2 capf)))
                (should-not (test-completion "base" (nth 2 capf)))
                (completion--replace (nth 0 capf) (nth 1 capf) "item"))
              (hottm-pg-insert-structure t)
              (should (looking-back "r ( base; value ::= item; law; trace" start))
              (should (= start (proof-unprocessed-begin)))
              (should (eq focus (selected-window)))
              (hottm-pg-structure-test--process))
            (let ((query (hottm-pg--query (hottm-pg--session) "Print Structure TestShared")))
              (should (string-search "Field value from l (TestParent.value) and r (TestPeer.item)" query))
              (should (string-search "Field law from l (TestParent.law) and r (TestPeer.law)" query)))
            (insert "Prod Inductive TestNext := shared  :> TestShared.\n")
            (search-backward " :>")
            (hottm-pg-insert-structure t)
            (should (looking-back "( base; value; law; trace )" boundary))
            (hottm-pg-structure-test--process)
            (insert "Prod Inductive TestGrandchild := child  :> TestChild.\n")
            (search-backward " :>")
            (hottm-pg-insert-structure t)
            (should (looking-back "( carrier; value; law; fixed )" boundary))
            (hottm-pg-structure-test--process)
            (let ((start (point))
                  (completing-read-function
                   (lambda (_prompt candidates &rest _)
                     (should (test-completion "TestChild" candidates))
                     "TestChild")))
              (insert "child ")
              (hottm-pg-insert-structure t)
              (should (equal (buffer-substring-no-properties start (point))
                             "child ( carrier; value; law; fixed ) :> TestChild"))
              (delete-region start (point))
              (insert "child ( value; other ::= value ) :> TestChild")
              (search-backward ")")
              (let ((tick (buffer-chars-modified-tick)))
                (should-error (hottm-pg-insert-structure t) :type 'user-error)
                (should (= tick (buffer-chars-modified-tick))))
              (delete-region start (point-max))))
          (insert "Prod Inductive Trip : Two → Type :=\n"
                  "| start (bit : Two) : Trip bit\n"
                  "| stop bit : Two; law : bit = Two.zero; : Trip bit\n"
                  "| finish : Trip Two.one.\nGoal Trip Two.zero.\nProof.\n")
          (hottm-pg-structure-test--process)
          (let ((names (hottm-pg--discover 'hottm-pg-name)))
            (dolist (name '("Trip.start" "Trip.stop" "Trip.start.pred" "Trip.stop.pred"
                            "Trip.stop.bit_completion_at" "Trip.stop.pack" "Trip.finish.literal"))
              (should (gethash name names))))
          (insert "refine '(")
          (let ((start (point)))
            (hottm-pg-structure-test--insert
             "Trip.stop" "Trip.stop.literal\n           {| bit := _;\n              law := _ |}" '("Trip"))
            (save-excursion
              (goto-char start)
              (search-forward "bit := _") (delete-char -1) (insert "Two.zero")
              (search-forward "law := _") (delete-char -1) (insert "refl _")))
          (insert ").\nDefined.\nGoal Trip Two.one.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "exact ")
          (hottm-pg-structure-test--insert "Trip.finish" "Trip.finish.literal")
          (insert ".\nDefined.\n")
          (hottm-pg-structure-test--process)
          (insert "Prod Inductive ReflexiveRelation := type : Type; relation : EndoRelation type;"
                  " witness : ∏ x : type, relation x x.\nGoal ReflexiveRelation.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine '(")
          (let ((start (point)))
            (hottm-pg-structure-test--insert
             "ReflexiveRelation"
             "ReflexiveRelation.literal\n           {| type := _;\n              relation := _;\n              witness := _ |}")
            (save-excursion
              (goto-char start)
              (search-forward "type := _") (delete-char -1) (insert "One")
              (search-forward "relation := _") (delete-char -1) (insert "@eq One")))
          (insert ").\nexact (fun x => refl x).\nDefined.\nGoal @AsymmetricRelation One.\nProof.\n")
          (hottm-pg-structure-test--process)
          (insert "refine '(")
          (let ((start (point)))
            (hottm-pg-structure-test--insert
             "AsymmetricRelation"
             "AsymmetricRelation.literal\n           {| relation := _;\n              witness := _ |}")
            (save-excursion
              (goto-char start)
              (search-forward "relation := _") (delete-char -1) (insert "(fun _ _ => Zero)")))
          (insert ").\nexact (fun x y p q => p).\nDefined.\n")
          (hottm-pg-structure-test--process))
      (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
      (when-let* ((buf (find-buffer-visiting client)))
        (with-current-buffer buf (set-buffer-modified-p nil))
        (kill-buffer buf)))))

(declare-function proof-assert-next-command-interactive "pg-user" ())
(declare-function proof-retract-until-point "proof-script" (&optional undo-action displayflags))

(ert-deftest hottm-pg-higher-walkthrough-replay ()
  "Step, undo and replay the actual walkthrough through Proof General."
  (let* ((root (locate-dominating-file default-directory "Foundation/Relation.v"))
         (client (and root (expand-file-name "Tests/HIT/Walkthrough.v" root))))
    (skip-unless (and noninteractive client (file-readable-p client) (executable-find "rocq")))
    (unwind-protect
        (progn
          (find-file client)
          (goto-char (point-min))
          (let ((start (search-forward "Require Import HigherCells."))
                (end (save-excursion (search-forward "tile : ∏ a : A, u a = v a."))))
            (proof-assert-until-point)
            (proof-shell-wait nil 90)
            (should (= start (proof-unprocessed-begin)))
            (dotimes (pass 2)
              (proof-assert-next-command-interactive)
              (proof-shell-wait nil 90)
              (ert-info ((or proof-shell-last-output "No prover output"))
                (should (= end (proof-unprocessed-begin))))
              (when (zerop pass)
                (goto-char start)
                (proof-retract-until-point)
                (proof-shell-wait nil 30)
                (should (= start (proof-unprocessed-begin)))))
            (goto-char (point-max))
            (proof-assert-until-point)
            (proof-shell-wait nil 150)
            (ert-info ((or proof-shell-last-output "No prover output"))
              (should (= (proof-unprocessed-begin) (1- (point-max)))))
            (dolist (name '("send_beta_filling" "read_beta_turn" "travel_beta_join"))
              (should (string-match-p name (hottm-pg--query (hottm-pg--session)
                                                            (concat "Check " name)))))))
      (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
      (when-let* ((buf (find-buffer-visiting client))) (kill-buffer buf)))))

(provide 'hottm-pg-structure-tests)
;;; hottm-pg-structure-tests.el ends here
