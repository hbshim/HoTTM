;;; hottm-pg-eldoc-tests.el --- Eldoc regressions  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-retract-until-point "proof-script" (&optional undo-action displayflags))
(defvar proof-query-file-save-when-activating-scripting)
(defvar proof-shell-last-prompt)

(defun hottm-pg-eldoc-test--process ()
  (goto-char (point-max))
  (proof-assert-until-point)
  (proof-shell-wait nil 30)
  (ert-info (proof-shell-last-output)
    (should (>= (proof-unprocessed-begin) (1- (point-max))))))

(defun hottm-pg-eldoc-test--await (predicate)
  (let ((deadline (+ (float-time) 5)))
    (while (and (not (funcall predicate)) (< (float-time) deadline))
      (accept-process-output nil 0.02))
    (should (funcall predicate))))

(defun hottm-pg-eldoc-test--at (text)
  (goto-char (point-max))
  (search-backward text)
  (unless (or (string-prefix-p "_" text) (= (length text) 1)) (forward-char)))

(defun hottm-pg-eldoc-test--doc (text)
  (hottm-pg-eldoc-test--at text)
  (let (done doc)
    (should (hottm-pg-eldoc (lambda (&rest result) (setq doc result done t))))
    (hottm-pg-eldoc-test--await (lambda () done))
    doc))

(defun hottm-pg-eldoc-test--state ()
  (let ((session (hottm-pg--session)))
    (list (proof-unprocessed-begin)
          (mapcar (lambda (cmd) (hottm-pg--query session cmd))
                  '("Show" "Show Proof" "Show Existentials"))
          (mapcar (lambda (buf) (and (buffer-live-p buf)
                                     (with-current-buffer buf (buffer-string))))
                  (list proof-response-buffer proof-goals-buffer))
          (selected-window) (mapcar #'window-buffer (window-list)))))

(defun hottm-pg-eldoc-test--close (file)
  (when (proof-shell-live-buffer) (proof-shell-exit t))
  (when-let* ((buf (find-buffer-visiting file)))
    (with-current-buffer buf (set-buffer-modified-p nil))
    (kill-buffer buf)))

(ert-deftest hottm-pg-eldoc-live-ordinary ()
  (skip-unless (and noninteractive (executable-find "rocq")))
  (let* ((dir (make-temp-file "rocq-eldoc-" t))
         (file (expand-file-name "Client.v" dir))
         (proof-query-file-save-when-activating-scripting nil))
    (unwind-protect
        (progn
          (with-temp-file file
            (insert "Module RR.\nRecord Rel := Build { car : Type; rel : car -> car -> Type;"
                    " wit : forall x:car, rel x x }.\nEnd RR.\nImport RR.\n"
                    "Record Box (T : Type) := { value : T }.\nSet Printing Width 44.\n"
                    "Goal forall (A:Type) (R:A->A->Type), (forall x:A, R x x) -> nat -> RR.Rel.\n"
                    "intros A R h wit.\n"))
          (find-file file)
          (hottm-pg-eldoc-test--process)
          (let ((start (point-max)) (state (hottm-pg-eldoc-test--state)))
            (insert "  refine {| RR.car := A;\n            RR.rel := R;\n            RR.wit := _")
            (let ((doc (hottm-pg-eldoc-test--doc "RR.wit")))
              (should (equal doc '("forall x : A, R x x" :thing "RR.wit (expected)")))
              ;; Both positions denote the same field; the prompt must stay put.
              (let ((prompt proof-shell-last-prompt))
                (should (equal doc (hottm-pg-eldoc-test--doc "_")))
                (should (equal prompt proof-shell-last-prompt))))
            (goto-char (point-max))
            (insert " |}.\nCheck eq_rect. Check RR.Build. Check h. Check UnknownHere.\n")
            (should (string-match-p "forall" (car (hottm-pg-eldoc-test--doc "RR.Build"))))
            (should (string-match-p "R x x" (car (hottm-pg-eldoc-test--doc "h."))))
            (should (equal '(nil) (hottm-pg-eldoc-test--doc "UnknownHere")))
            (let ((long (car (hottm-pg-eldoc-test--doc "eq_rect"))))
              (should (string-match-p "\n" long))
              (should-not (string-match-p "Expands to:" long)))
            ;; Point changes twice while the real queue is handling a request.
            (let (old middle latest)
              (hottm-pg-eldoc-test--at "refine")
              (hottm-pg-eldoc (lambda (&rest _) (setq old t)))
              (should proof-shell-busy)
              (hottm-pg-eldoc-test--at "RR.Build")
              (hottm-pg-eldoc (lambda (&rest _) (setq middle t)))
              (hottm-pg-eldoc-test--at "h.")
              (hottm-pg-eldoc (lambda (type &rest _) (setq latest type)))
              (hottm-pg-eldoc-test--await (lambda () latest))
              (should (string-match-p "R x x" latest))
              (should-not old) (should-not middle))
            ;; A foreground query can overtake an idle ElDoc lookup.
            (hottm-pg-eldoc-test--at "RR.car")
            (let (doc)
              (should (hottm-pg-eldoc (lambda (type &rest _) (setq doc type))))
              (should proof-shell-busy)
              (should (string-match-p "nat" (hottm-pg--query (hottm-pg--session) "Check nat")))
              (hottm-pg-eldoc-test--await (lambda () doc))
              (should (equal doc "Type")))
            (should (equal state (hottm-pg-eldoc-test--state)))
            ;; On a bare record label, a shadowing proof hypothesis named wit
            ;; must not be mistaken for the projection.  Each fallback keeps
            ;; the output and the active proof intact.
            (dolist (template '("refine {| RR.car := A; RR.rel := UnknownHere; wit := _ |}."
                                "refine {| RR.car := _; RR.rel := _; wit := _ |}."
                                "refine (fun A => {| RR.car := A; RR.rel := R; wit := _ |})."
                                "Check 0. refine {| RR.car := A; RR.rel := R; wit := _ |}."
                                "refine {| RR.car := ltac:(exact A); RR.rel := R; wit := _ |}."))
              (delete-region start (point-max))
              (goto-char start) (insert template)
              (let ((doc (hottm-pg-eldoc-test--doc "_ |}")))
                (should (string-match-p "Rel" (car doc)))
                (should-not (string-match-p "expected" (plist-get (cdr doc) :thing)))))
            (should (equal state (hottm-pg-eldoc-test--state)))
            (delete-region start (point-max))
            (goto-char start)
            (insert "exact {| RR.car := A; RR.rel := R; RR.wit := h |}.\nDefined.\n"
                    "Set Printing Universes.\n")
            (hottm-pg-eldoc-test--process)
            ;; The enclosing type supplies the otherwise unknown record parameter.
            (let ((at (point-max)))
              (insert "Definition boxed : Box nat := (* provisional *) {| value := _")
              (should (equal '("nat" :thing "value (expected)") (hottm-pg-eldoc-test--doc "_")))
              (delete-region at (point-max)))
            (let ((decl (point-max)))
              (insert "Definition UnknownHere := 0.\n")
              (should (equal '(nil) (hottm-pg-eldoc-test--doc "UnknownHere")))
              (hottm-pg-eldoc-test--process)
              (should (equal "nat" (car (hottm-pg-eldoc-test--doc "UnknownHere"))))
              (goto-char decl)
              (proof-retract-until-point)
              (proof-shell-wait nil 20)
              (should (equal '(nil) (hottm-pg-eldoc-test--doc "UnknownHere"))))
            (goto-char (point-max)) (insert "Check eq_rect.\n(* RR.wit *)\n")
            (should (string-match-p "Type@{" (car (hottm-pg-eldoc-test--doc "eq_rect"))))
            (hottm-pg-eldoc-test--at "RR.wit")
            (should-not (hottm-pg-eldoc #'ignore))))
      (hottm-pg-eldoc-test--close file)
      (delete-directory dir t))))

(ert-deftest hottm-pg-eldoc-live-hottm ()
  (let* ((root (locate-dominating-file default-directory "Foundation/Relation.v"))
         (client (and root (expand-file-name "Tests/Integration/HigherInductives.v" root))))
    (skip-unless (and noninteractive client (file-readable-p client) (executable-find "rocq")))
    (unwind-protect
        (progn
          (find-file client)
          (hottm-pg-eldoc-test--process)
          (insert "\nModule ElDocExample.\nProd Inductive ReflexiveRelation := { type : Type;"
                  " relation : EndoRelation type; witness : ∏ x:type, relation x x }.\n"
                  "Set Printing Universes.\nSet Printing Width 54.\n"
                  "Goal ∏ (A : Type) (R : EndoRelation A), (∏ x : A, R x x) → ReflexiveRelation.\n"
                  "Proof. intros A R h.\n")
          (hottm-pg-eldoc-test--process)
          (let ((state (hottm-pg-eldoc-test--state)) (start (point-max)))
            (insert "  refine '({| ReflexiveRelation.type := A;\n"
                    "             ReflexiveRelation.relation := R;\n"
                    "             ReflexiveRelation.witness := _ |}).\n"
                    "Check eq_dom_rect. Check Sig.lift. Check ReflexiveRelation.pred. Check refl. Check h.\n")
            (dolist (name '("ReflexiveRelation.witness" "_ |}"))
              (should (equal '("∏ x : A, R x x" :thing "ReflexiveRelation.witness (expected)")
                             (hottm-pg-eldoc-test--doc name))))
            (dolist (name '("eq_dom_rect" "Sig.lift" "ReflexiveRelation.pred" "refl"))
              (let ((type (car (hottm-pg-eldoc-test--doc name))))
                (should (string-match-p "∏" type))
                (should (string-match-p "@{" type))))
            (should (string-match-p "R x x" (car (hottm-pg-eldoc-test--doc "h."))))
            (should (equal state (hottm-pg-eldoc-test--state)))
            (delete-region start (point-max))
            (goto-char start)
            (insert "  refine '({| ReflexiveRelation.type := A; ReflexiveRelation.relation := R;"
                    " ReflexiveRelation.witness := _ |}).\n  exact h.\nDefined.\n"
                    "Definition change_input {A B C : Type} (e : A ≃ B) (f : A → C) : B → C.\n"
                    "Proof. trocq_path (ua e) using e in f as k. exact k. Defined.\n"
                    "Higher Inductive Interval := { {| left : Interval | right : Interval }; "
                    "along : left = right :> Interval; }.\n"
                    "Check Interval_rect_beta_along.\nEnd ElDocExample.\n")
            (hottm-pg-eldoc-test--process)))
      (hottm-pg-eldoc-test--close client))))

(provide 'hottm-pg-eldoc-tests)
;;; hottm-pg-eldoc-tests.el ends here
