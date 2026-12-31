;;; hottm-pg-readable-tests.el --- On-demand reading copies  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)
(declare-function coq-mode "coq-mode" ())
(declare-function hottm-pg-insert-readable-proof "hottm-pg-readable" ())
(defvar proof-queue-span)
(defvar proof-locked-span)
(defvar proof-shell-busy)
(defvar proof-cancel-preparation)

(defmacro hottm-pg-readable-test--buffer (text &rest body)
  (declare (indent 1))
  `(with-temp-buffer
     (coq-mode)
     (buffer-enable-undo)
     (insert ,text)
     (goto-char (point-min))
     ,@body))

(defun hottm-pg-readable-test--refuse ()
  (let ((tick (buffer-chars-modified-tick)) (here (point)) (undo buffer-undo-list))
    (should-error (hottm-pg-insert-readable-proof) :type 'user-error)
    (should (= here (point)))
    (should (= tick (buffer-chars-modified-tick)))
    (should (eq undo buffer-undo-list))))

(defun hottm-pg-readable-test--comment ()
  (save-excursion
    (goto-char (point-min))
    (search-forward "(* Readable proof")
    (let ((start (match-beginning 0)))
      (goto-char start)
      (should (forward-comment 1))
      (prog1 (buffer-substring-no-properties start (point))
        (should-not (search-forward "(* Readable proof" nil t))))))

(ert-deftest hottm-pg-readable-insert-refresh-and-undo ()
  (let* ((statement "  Lemma first@{u} (X : Type@{u}) (x : X) : x = x.\n")
         (proof "  Proof. exact (@refl@{u} X x). Defined.\n")
         (script (concat statement proof "Check first.\n")))
    (hottm-pg-readable-test--buffer script
      (search-forward "first")
      (undo-boundary)
      (call-interactively #'hottm-pg-insert-readable-proof)
      (should (string-prefix-p (concat statement "  (* Readable proof") (buffer-string)))
      (should (string-suffix-p (concat proof "Check first.\n") (buffer-string)))
      (should (string-search "     Proof.\n       exact (@refl X x).\n     Defined."
                             (hottm-pg-readable-test--comment)))
      (undo-boundary)
      (undo-only)
      (should (equal script (buffer-string)))
      (goto-char (point-min))
      (search-forward "exact")
      (hottm-pg-insert-readable-proof)
      ;; Unsaved proof edits, including a change invisible in the copy.
      (search-forward "@{u}") (replace-match "@{v}")
      (let ((tick (buffer-chars-modified-tick)) (undo buffer-undo-list) (here (point)))
        (hottm-pg-insert-readable-proof)
        (should (= here (point)))
        (should (= tick (buffer-chars-modified-tick)))
        (should (eq undo buffer-undo-list)))
      (search-forward " X x") (replace-match " X y")
      (let ((before (buffer-string)))
        (undo-boundary)
        (hottm-pg-insert-readable-proof)
        (should (string-search "exact (@refl X y)." (hottm-pg-readable-test--comment)))
        (should (looking-at "). Defined"))
        (undo-boundary)
        (undo-only)
        (should (equal before (buffer-string)))))))

(ert-deftest hottm-pg-readable-direct-with-documentation ()
  (let ((script (concat "  (** @math [1.1.10] Equality of x with itself. *)\n"
                        "  (** Documentation. *)\n  #[local]\n"
                        "  Polymorphic Definition d'@{u |} {A : Type@{u}} (x : A) :=\n"
                        "    let y := x in @M.f@{Type ; u} A (arg := y).\n")))
    (hottm-pg-readable-test--buffer script
      (search-forward "#[local]")
      (hottm-pg-insert-readable-proof)
      (should (string-suffix-p script (buffer-string)))
      (let ((copy (hottm-pg-readable-test--comment)))
        (should (string-search "Definition d' {A : Type} (x : A) :=" copy))
        (should (string-search "let y := x in @M.f A (arg := y)." copy))
        (should-not (string-search "@math" copy)))
      (let ((tick (buffer-chars-modified-tick)))
        (hottm-pg-insert-readable-proof)
        (should (= tick (buffer-chars-modified-tick)))))))

(ert-deftest hottm-pg-readable-nested-comments-strings-and-notation ()
  (let* ((note "(* handwritten (* Qed. (* A@{inner} *) *) still here *)")
         (quote "\"a. \"\"Qed.\"\" @f@{u} (* paired *)\"")
         (script (concat "(* Definition bogus := \".\". *)\n"
                         "Lemma β@{i} (A : Type@{i}) : A.\n" note "\n"
                         "Proof using A.\n  idtac " quote ".\n  " note "\n"
                         "  - exact ((@Foo.f'@{i 0 _} _ x.1)⁻¹ · p)%_eq.\nQed.\n"
                         "Definition next := unfinished")))
    (hottm-pg-readable-test--buffer script
      (search-forward "idtac")
      (hottm-pg-insert-readable-proof)
      (let ((copy (hottm-pg-readable-test--comment)))
        (should (string-search "Proof using A." copy))
        (should (string-search quote copy))
        (should (string-search note copy))
        (should (string-search "- exact ((@Foo.f' _ x.1)⁻¹ · p)%_eq." copy))
        (should-not (string-search "unfinished" copy)))
      (should (string-search (concat note "\n(* Readable") (buffer-string))))))

(ert-deftest hottm-pg-readable-without-proof-keyword ()
  (hottm-pg-readable-test--buffer
      "Definition p (A : Type) (x : A) : x = x.\n  { exact (refl@{u} x). }\nDefined."
    (goto-char (point-max))
    (hottm-pg-insert-readable-proof)
    (should (string-search "{ exact (refl x). }" (hottm-pg-readable-test--comment)))
    (should (string-search "  (* Readable" (buffer-string)))))

(ert-deftest hottm-pg-readable-preserves-edited-and-duplicate-comments ()
  (dolist (edit '("Readable proof" "exact" "hottm-pg:" duplicate))
    (hottm-pg-readable-test--buffer "Lemma a : A.\nProof. exact f@{u}. Qed."
      (hottm-pg-insert-readable-proof)
      (goto-char (point-min))
      (if (eq edit 'duplicate)
          (progn (forward-line 1) (insert (hottm-pg-readable-test--comment) "\n"))
        (search-forward edit) (replace-match "edited"))
      (goto-char (point-max))
      (hottm-pg-readable-test--refuse))))

(ert-deftest hottm-pg-readable-rejects-unsafe-or-incomplete-source ()
  (dolist (source '("Definition x := f@{u" "Definition x := f@{u}" "Definition x := ."
                    "Definition x := (f@{u}]." "Definition x := (f@{u} x." "Definition x := \"oops."
                    "Definition x := \"*)\"." "Definition x := \"(*\"."
                    "Definition x := f@{u} (* unfinished."
                    "Definition x := f@{u}\nDefinition y := g."
                    "Definition x := (a @{term} b)."
                    "Lemma x : A. Proof. exact x." "Lemma x : A. Proof. Abort."
                    "Lemma x : A. Proof. exact x Qed." "Lemma x : A. Admitted."
                    "Lemma x : A. Proof. exact x.\nLemma y : B. Proof. exact y. Qed."
                    "Lemma x : A. Proof. (* Qed. *)" "Check x."
                    "Lemma x : . Proof. exact x. Defined."
                    "Lemma x : A. Proof. exact . Defined."
                    "Goal A. Proof. exact x. Defined."))
    (ert-info (source)
      (hottm-pg-readable-test--buffer source
        (hottm-pg-readable-test--refuse)))))

(ert-deftest hottm-pg-readable-rejects-protected-regions ()
  (hottm-pg-readable-test--buffer "Lemma a : A.\nProof. exact f@{u}. Qed."
    (search-forward "Proof.")
    (let ((buffer-read-only t)) (hottm-pg-readable-test--refuse))
    (let ((proof-shell-busy 'advancing)) (hottm-pg-readable-test--refuse))
    (let ((proof-cancel-preparation #'ignore)) (hottm-pg-readable-test--refuse))
    (let ((lock (make-overlay 1 6)))
      (let ((proof-locked-span lock)) (hottm-pg-readable-test--refuse))
      (let ((proof-queue-span lock)) (hottm-pg-readable-test--refuse))
      (move-overlay lock (point) (1+ (point)))
      (overlay-put lock 'read-only t)
      (hottm-pg-readable-test--refuse)
      (delete-overlay lock))
    (save-restriction
      (narrow-to-region 2 (point-max))
      (hottm-pg-readable-test--refuse))
    (put-text-property (point) (1+ (point)) 'read-only t)
    (hottm-pg-readable-test--refuse)))

(ert-deftest hottm-pg-readable-binding-and-source-isolation ()
  (let* ((leading "Definition a := v. (* note about a *)\n")
         (script (concat leading "(** @math A cue. *)\n"
                         "Definition b := @Foo.bar@{u} {x}.\n")))
    (hottm-pg-readable-test--buffer script
      (search-forward "Definition b")
      (let ((keys (mapcar #'key-binding (list (kbd "M-;") (kbd "C-M-;"))))
            (submit (and (boundp 'proof-prepare-command-function)
                         (symbol-value 'proof-prepare-command-function))))
        (cl-letf (((symbol-function 'call-process) (lambda (&rest _) (ert-fail "Subprocess")))
                  ((symbol-function 'make-process) (lambda (&rest _) (ert-fail "Subprocess"))))
          (hottm-pg-insert-readable-proof))
        (should (equal keys (mapcar #'key-binding (list (kbd "M-;") (kbd "C-M-;")))))
        (should (eq submit (and (boundp 'proof-prepare-command-function)
                                (symbol-value 'proof-prepare-command-function))))
        (should (string-prefix-p (concat leading "(* Readable proof") (buffer-string)))
        (should (string-search "@Foo.bar {x}." (hottm-pg-readable-test--comment)))
        (when (eq (cadr keys) 'coq-insert-math-comment)
          (let ((tick (buffer-chars-modified-tick)))
            (call-interactively (cadr keys))
            (should (looking-at "A cue"))
            (should (= tick (buffer-chars-modified-tick)))))))))

(ert-deftest hottm-pg-readable-source-selection ()
  (hottm-pg-readable-test--buffer
      "Lemma a : A. Proof. exact a@{u}. Qed. Definition b := b@{v}."
    (search-forward "Qed.")
    (hottm-pg-insert-readable-proof)
    (should (string-search "exact a." (hottm-pg-readable-test--comment)))
    (should (string-suffix-p "Qed. Definition b := b@{v}." (buffer-string))))
  (hottm-pg-readable-test--buffer
      "(* Definition ignored := y. *)\nDefinition real := f@{u}.\nCheck real.\n"
    (search-forward "ignored")
    (hottm-pg-readable-test--refuse)
    (search-forward "Check")
    (hottm-pg-readable-test--refuse))
  (hottm-pg-readable-test--buffer
      "Lemma a : A.\nProof.\n  idtac \"first\nsecond@{u}\". exact a@{u}.\nQed.\n"
    (hottm-pg-insert-readable-proof)
    (should (string-search "\"first\nsecond@{u}\"" (hottm-pg-readable-test--comment)))
    (goto-char 1)
    (search-forward "Readable proof")
    (let ((tick (buffer-chars-modified-tick)))
      (hottm-pg-insert-readable-proof)
      (should (= tick (buffer-chars-modified-tick))))))

(ert-deftest hottm-pg-readable-large-instance ()
  (let* ((levels (mapconcat #'identity (make-list 137000 "Set") " "))
         (proof (concat "Proof. exact (@long_name@{" levels "} _ x). Defined."))
         (source (concat "Theorem large : T.\n" proof)))
    (hottm-pg-readable-test--buffer source
      (goto-char 300000)
      (hottm-pg-insert-readable-proof)
      (should (string-search "exact (@long_name _ x)." (hottm-pg-readable-test--comment)))
      (should (string-suffix-p proof (buffer-string))))))

(provide 'hottm-pg-readable-tests)
;;; hottm-pg-readable-tests.el ends here
