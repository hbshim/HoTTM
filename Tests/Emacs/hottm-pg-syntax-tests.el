;;; hottm-pg-syntax-tests.el --- Syntax regressions  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

(defvar hottm-pg-test-syntax t)

(defmacro hottm-pg-syntax-test--buffer (contents &rest body)
  (declare (indent 1))
  `(let ((hottm-pg-syntax hottm-pg-test-syntax)
          (hottm-pg-declaration-weight 'bold))
     (with-temp-buffer
       (coq-mode)
       (insert ,contents)
       ,@body)))

(defun hottm-pg-syntax-test--indent (text)
  (hottm-pg-syntax-test--buffer text
    (let ((inhibit-message t))
      (indent-region (point-min) (point-max))
      (buffer-substring-no-properties (point-min) (point-max)))))

(defun hottm-pg-syntax-test--face (word &optional occurrence)
  (goto-char (point-min))
  (search-forward word nil nil (or occurrence 1))
  (get-text-property (match-beginning 0) 'face))

(ert-deftest hottm-pg-indent-both-layouts ()
  (dolist (expected
           '("Higher Inductive Interval :=\n  | i0 : Interval\n  | i1 : Interval;\n  seg : i0 = i1 :> Interval.\n"
             "Higher Inductive Circle :=\n  base : Circle;\n  loop : base = base.\n"
             "Module M.\n  Higher Inductive? Bouquet :=\n    | p : Bouquet\n    | q : Bouquet;\n    a : p=q;\n    b : q=p.\n  Check p.\nEnd M.\n"
             "Structure Span@{u} (A : Type@{u}) :=\n  base : A;\n  element : base = base.\n"
             "Inductive? CheckEdge :=\n  z : CheckEdge;\n  p : z = z.\n"
             "Inductive Arc :=\n  | left : Arc\n  | right : Arc;\n  edge : left = right.\n"
             "Prod Inductive Pair :=\n  base : Type;\n  item : base.\n"))
    (let ((text (replace-regexp-in-string "^ +" "" expected)))
      (dotimes (_ 3)
        (setq text (hottm-pg-syntax-test--indent text))
        (should (equal text expected))))))

(ert-deftest hottm-pg-aligns-inline-ordinary-constructors ()
  (dolist (kw '("Inductive" "CoInductive" "Variant"))
    (let* ((head (concat kw " Two := "))
           (result (hottm-pg-syntax-test--indent (concat head "| zero : Two\n| one : Two.\nCheck Two.\n"))))
      (should (equal result (concat head "| zero : Two\n" (make-string (length head) ?\s)
                                    "| one : Two.\nCheck Two.\n")))
      (should (equal result (hottm-pg-syntax-test--indent result))))))

(ert-deftest hottm-pg-preserves-proof-general-indentation ()
  (dolist (script
           '("Inductive Two :=\n| zero : Two\n| one : Two.\n"
             "Module M.\nInductive T : Type\n:= | z : T\n| s : T.\nCheck T.\nEnd M.\n"
             "Definition v := {| field :=\nmatch x with\n| zero => y\n| one => z\nend |}.\n"
             "Definition s := {x : A |\nP x}.\nDefinition k := \"line\n| text\".\n"
             "(* Higher Inductive X :=\n| foo\n| bar. *)\n"
             "Goal P.\nProof.\nfirst [ assumption\n| match goal with\n| h : P |- _ => exact h\nend ].\nQed.\n"
             "Inductive T :=\n| mk : match x with\n| true => A\n| false => B\nend → T.\n"))
    (let ((stock (let ((hottm-pg-test-syntax nil))
                   (hottm-pg-syntax-test--indent script))))
      (should (equal (hottm-pg-syntax-test--indent script) stock)))))

(ert-deftest hottm-pg-command-type-and-binder-faces ()
  (hottm-pg-syntax-test--buffer
      "Higher Inductive Alpha := a : Alpha; p : a=a.\nHigher Inductive? Beta := b : Beta; q : b=b.\nCheck Higher. Check HProp. Check Type. Check hPropSuffix. Check my_hProp.\nProd Inductive Struct := field : Type.\nDerive Predicates Struct. Trocq Derive Equiv witness.\nUnivalence Lemma gamma : Type.\nCheck (∏ a, ∑ b, ∀ c, HProp)."
    (font-lock-ensure)
    (dolist (entry '(("Higher" 1) ("Higher" 2) ("Inductive" 1) ("Inductive?" 1)
                     ("?" 1) ("Prod" 1) ("Predicates" 1) ("Trocq" 1) ("Univalence" 1)))
      (should (eq (apply #'hottm-pg-syntax-test--face entry) 'font-lock-keyword-face)))
    (should-not (hottm-pg-syntax-test--face "Higher" 3))
    (should (eq (hottm-pg-syntax-test--face "HProp") (hottm-pg-syntax-test--face "Type")))
    (should-not (hottm-pg-syntax-test--face "hPropSuffix"))
    (should-not (hottm-pg-syntax-test--face "my_hProp"))
    (dolist (symbol '("∏" "∑"))
      (should (eq (hottm-pg-syntax-test--face symbol) (hottm-pg-syntax-test--face "∀"))))))

(ert-deftest hottm-pg-overlays-only-declared-names ()
  (dolist (command '("Definition" "Inductive" "Higher Inductive" "Higher Definition" "Higher Inductive?"
                     "Theorem" "Lemma" "Corollary" "Proposition" "Record" "Class"
                     "Fixpoint" "Prod Inductive" "#[local] Polymorphic Definition" "Univalence Lemma"))
    (let* ((s (concat command " Alpha' : Type. Check Alpha'.\n"))
           (stock (let ((hottm-pg-test-syntax nil))
                    (hottm-pg-syntax-test--buffer s (font-lock-ensure) (hottm-pg-syntax-test--face "Alpha'")))))
      (hottm-pg-syntax-test--buffer s
        (font-lock-ensure)
        (should (equal (hottm-pg-syntax-test--face "Alpha'") (cons '(:weight bold) (and stock (list stock)))))
        (should-not (hottm-pg-syntax-test--face "Alpha'" 2))
        (let ((hottm-pg-declaration-weight 'semi-bold))
          (hottm-pg-setup-syntax) (font-lock-ensure)
          (should (equal (hottm-pg-syntax-test--face "Alpha'")
                         (cons '(:weight semi-bold) (and stock (list stock))))))
        (let ((hottm-pg-declaration-weight nil))
          (hottm-pg-setup-syntax) (font-lock-ensure)
          (should (equal (hottm-pg-syntax-test--face "Alpha'") stock))
          (should (eq (hottm-pg-syntax-test--face "Type") 'font-lock-type-face)))))))

(ert-deftest hottm-pg-comments-strings-and-tactic-positions ()
  (hottm-pg-syntax-test--buffer
      "(* outer (* Higher Inductive Hidden *) HProp *)\nDefinition text := \"Definition Inside HProp\".\nHigher (* note *) Inductive Real := a : Real; loop : a=a.\nGoal P.\nProof.\n  eq_elim? witness.\n  pathelim witness.\n  try trocq_path witness.\n  exact ua.\nQed.\nCheck ua. Check pathelim.\n"
    (font-lock-ensure)
    (should (eq (hottm-pg-syntax-test--face "Hidden") 'font-lock-comment-face))
    (should (eq (hottm-pg-syntax-test--face "HProp") 'font-lock-comment-face))
    (should (eq (hottm-pg-syntax-test--face "Inside") 'font-lock-string-face))
    (should (eq (hottm-pg-syntax-test--face "HProp" 2) 'font-lock-string-face))
    (should (eq (hottm-pg-syntax-test--face "note") 'font-lock-comment-face))
    (should (eq (hottm-pg-syntax-test--face "Higher" 2) 'font-lock-keyword-face))
    (should (member '(:weight bold) (hottm-pg-syntax-test--face "Real")))
    (dolist (tactic '("eq_elim?" "?" "pathelim" "trocq_path"))
      (should (eq (hottm-pg-syntax-test--face tactic) 'proof-tactics-name-face)))
    (should-not (hottm-pg-syntax-test--face "ua"))
    (should-not (hottm-pg-syntax-test--face "ua" 2))
    (should-not (hottm-pg-syntax-test--face "pathelim" 2))))

(ert-deftest hottm-pg-native-transfer-phrases ()
  (hottm-pg-syntax-test--buffer
      "Trocq Map Definition forget := Category.quiver.\nTrocq Print Graph forget.\nTrocq Derive Symmetry List.\nGoal A.\nProof.\n  trocq? with r.\n  trocq with r.\nAbort.\n"
    (font-lock-ensure)
    (dolist (word '("Map" "Print" "Graph" "Symmetry"))
      (should (eq (hottm-pg-syntax-test--face word) 'font-lock-keyword-face)))
    (should (member '(:weight bold) (hottm-pg-syntax-test--face "forget")))
    (should (eq (hottm-pg-syntax-test--face "?") 'proof-tactics-name-face))
    (should (eq (hottm-pg-syntax-test--face "trocq with") 'proof-tactics-name-face))))

(ert-deftest hottm-pg-refreshes-edited-role-lists ()
  (hottm-pg-syntax-test--buffer "Check MyPredicate. new_tactic x."
    (let ((hottm-pg-types '("MyPredicate")) (hottm-pg-tactics '("new_tactic")))
      (hottm-pg-setup-syntax) (hottm-pg-setup-syntax) (font-lock-ensure)
      (should (eq (hottm-pg-syntax-test--face "MyPredicate") 'font-lock-type-face))
      (should (eq (hottm-pg-syntax-test--face "new_tactic") 'proof-tactics-name-face)))
    (hottm-pg-setup-syntax) (font-lock-ensure)
    (should-not (hottm-pg-syntax-test--face "MyPredicate"))
    (should-not (hottm-pg-syntax-test--face "new_tactic"))))

(ert-deftest hottm-pg-refontifies-multiline-heading ()
  (hottm-pg-syntax-test--buffer "Definition\n (* remark *)\n Fancy : Type := HProp.\nCheck Fancy."
    (goto-char (point-min)) (search-forward "Fancy")
    (font-lock-ensure (line-beginning-position) (line-end-position))
    (should (member '(:weight bold) (hottm-pg-syntax-test--face "Fancy")))
    (goto-char (point-min)) (delete-region (point) (+ (point) 10)) (insert "Check")
    (font-lock-flush) (font-lock-ensure)
    (should-not (hottm-pg-syntax-test--face "Fancy"))))

(provide 'hottm-pg-syntax-tests)
;;; hottm-pg-syntax-tests.el ends here
