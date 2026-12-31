;;; hottm-pg-discovery-tests.el --- Live discovery and insertion  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

(defvar coq-prog-args)
(defvar coq-compile-before-require)
(defvar proof-shell-buffer)
(defvar proof-goals-buffer)
(defvar proof-response-buffer)
(defvar proof-query-file-save-when-activating-scripting)
(declare-function coq-query-result "coq-queries" (command))
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-retract-until-point "proof-script" (&optional undo-action displayflags))
(declare-function proof-shell-wait "proof-shell" (&optional interrupt-on-input timeoutsecs))
(declare-function proof-shell-exit "proof-shell" (&optional dont-ask))
(declare-function proof-unprocessed-begin "proof-script" ())

(defun hottm-pg-discovery-test--process ()
  (let ((target (save-excursion (skip-chars-backward " \n\t") (point))))
    (proof-assert-until-point)
    (proof-shell-wait nil 40)
    (should (= target (proof-unprocessed-begin)))))

(defun hottm-pg-discovery-test--snapshot ()
  (list (selected-window) (window-tree) (current-buffer)
        (get-buffer-process proof-shell-buffer) (proof-unprocessed-begin)
        (mapcar (lambda (b) (with-current-buffer b (buffer-string)))
                (list proof-goals-buffer proof-response-buffer))))

(defun hottm-pg-discovery-test--choose (command category prefix name result)
  (let* ((start (point))
         (before (hottm-pg-discovery-test--snapshot))
         (completing-read-function
          (lambda (_prompt table pred require-match initial &rest _)
            (should require-match)
            (should (equal initial prefix))
            (let ((md (completion-metadata initial table pred)))
              (should (eq category (completion-metadata-get md 'category)))
              (should (test-completion name table pred))
              (should (stringp (funcall (completion-metadata-get md 'annotation-function) name))))
            name)))
    (insert prefix)
    (call-interactively command)
    (should (equal (buffer-substring-no-properties start (point)) result))
    (should (equal before (hottm-pg-discovery-test--snapshot)))
    (delete-region start (point))))

(defun hottm-pg-discovery-test--close (file)
  (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
  (when-let* ((buf (find-buffer-visiting file)))
    (with-current-buffer buf (set-buffer-modified-p nil))
    (kill-buffer buf)))

(defun hottm-pg-test--script (source body &optional native)
  "Run BODY after processing SOURCE in a private PG script."
  (unless (and noninteractive (executable-find "rocq")) (ert-skip "Batch Rocq only"))
  (let* ((init (and native (getenv "DUNE_BUILD_DIR")
                    (expand-file-name "install/default/lib/HoTTM/discovery/hottm-pg-init.v"
                                      (getenv "DUNE_BUILD_DIR"))))
         (dir (make-temp-file "rocq-frontends-" t))
         (file (expand-file-name "Verification.v" dir))
         (proof-query-file-save-when-activating-scripting nil)
         (coq-compile-before-require nil))
    (unwind-protect
        (progn
          (with-temp-file file (insert source))
          (find-file file)
          (when native
            (unless (and init (file-readable-p init)) (ert-skip "Build the discovery plugin"))
            ;; This probe supplies its own complete load path. A surrounding
            ;; _CoqProject must not replace the arguments on activation.
            (setq-local coq-use-project-file nil)
            (setq-local coq-prog-args
                        (append (list "-q" "-l" init)
                                (when (eq native 'foundation)
                                  (list "-boot" "-noinit"
                                        "-R" (expand-file-name "Ltac2" (getenv "TROCQ_PREFIX")) "Ltac2"
                                        "-R" (expand-file-name "Trocq" (getenv "TROCQ_PREFIX")) "Trocq"
                                        "-R" (expand-file-name "default" (getenv "DUNE_BUILD_DIR"))
                                        "HoTTM")))))
          (goto-char (point-max))
          (should-not (hottm-pg-completion-at-point))
          (hottm-pg-discovery-test--process)
          (funcall body))
      (when completion-in-region-mode (completion-in-region-mode -1))
      (hottm-pg-discovery-test--close file)
      (delete-directory dir t))))

(defun hottm-pg-test--input (source prefix)
  (goto-char (proof-unprocessed-begin))
  (delete-region (point) (point-max))
  (insert "\n" source)
  (search-backward prefix)
  (forward-char (length prefix)))

(defmacro hottm-pg-test--literal (selection &rest body)
  "Allow lookups through SELECTION, then count queries and verification in BODY."
  (declare (indent 1))
  `(let ((select (symbol-function ',selection))
         (query (symbol-function 'hottm-pg--query))
         (verify (symbol-function 'hottm-pg--verified))
         selected calls)
     (cl-letf (((symbol-function ',selection)
                (lambda (&rest args) (prog1 (apply select args) (setq selected t))))
               ((symbol-function 'hottm-pg--query)
                (lambda (&rest args)
                  (when selected (push (cadr args) calls))
                  (apply query args)))
               ((symbol-function 'hottm-pg--verified)
                (lambda (&rest args)
                  (when selected (push 'verify calls))
                  (apply verify args))))
       ,@body
       (should selected)
       (should-not calls))))

(defun hottm-pg-test--literal-cases (choose)
  "Exercise CHOOSE in ordinary Rocq and HoTTM with an open goal."
  (dolist (native '(nil foundation))
    (hottm-pg-test--script
     (if native
         "From HoTTM Require Import Foundation.\nGoal ∏ φlocal : One, One. Proof. intro φlocal."
       (concat "Module QuiverH. Definition Hom := O. End QuiverH.\n"
               "Goal forall φlocal : nat, nat. Proof. intro φlocal."))
     (lambda ()
       (let ((state (hottm-pg-discovery-test--snapshot))
             (goal (coq-query-result "Show")))
         (dolist (row '(("unfold " "" "QuiverH.Hom" "")
                        ("unfold " "QuiverH.Ho" "QuiverH.Hom" "")
                        ("unfold " "QuiverH.Ho" "QuiverH.Hom" ".")
                        ("unfold " "QuiverH.H" "QuiverH.Hom" " in h." "m")
                        ("cbn in p,q.\n  unfold f, " "QuiverH.Ho" "QuiverH.Hom" ", g in h; cbn.")
                        ("refine (fun x => (" "QuiverH.Ho" "QuiverH.Hom" "")
                        ("Check (fun φlocal : nat => " "φloc" "φlocal" ").")))
           (pcase-let ((`(,before ,prefix ,name ,after . ,suffix) row))
             (hottm-pg-test--input (concat before prefix (car suffix) after) (concat before prefix))
             (let ((original (buffer-string)))
               (undo-boundary)
               (funcall choose prefix name)
               (should (equal (buffer-substring-no-properties (proof-unprocessed-begin) (point-max))
                              (concat "\n" before name after)))
               (should (equal state (hottm-pg-discovery-test--snapshot)))
               (undo-boundary)
               (undo-only 1)
               (should (equal original (buffer-string))))))
         (should (equal goal (coq-query-result "Show")))))
     native)))

(ert-deftest hottm-pg-discovery-native-grammar ()
  (should (equal (hottm-pg--grammar-rule "ghost; \"Check\"; constr")
                 '("Check" . "term")))
  (should (equal (hottm-pg--grammar-rule "\"Trocq\"; \"Map\"; reference")
                 '("Trocq Map" . "name")))
  (should-not (hottm-pg--grammar-rule "unknown_location; \"Check\"; constr"))
  (should-not (hottm-pg--grammar-argument "unknown_argument")))

(ert-deftest hottm-pg-discovery-literal-minibuffer ()
  (hottm-pg-test--literal-cases
   (lambda (prefix name)
     ;; Drive the real completing-read minibuffer, including its initial text.
     (use-local-map (copy-keymap (current-local-map)))
     (local-set-key [f11] #'hottm-pg-insert-name)
     (hottm-pg-test--literal hottm-pg--read
       (execute-kbd-macro (vconcat [f11] (string-remove-prefix prefix name) [13]))))))

(ert-deftest hottm-pg-discovery-target-safety ()
  (hottm-pg-test--script
   "Definition chosen := O."
   (lambda ()
     (hottm-pg-test--input "unfold chos." "chos")
     (let ((state (hottm-pg-discovery-test--snapshot))
           (original (buffer-string)))
       (let ((buffer-read-only t))
         (should-error (call-interactively #'hottm-pg-insert-name) :type 'buffer-read-only)
         (should-not (let ((this-command 'completion-at-point)) (hottm-pg-completion-at-point))))
       ;; A callback returning in another buffer must not redirect the edit.
       (let ((source (current-buffer)))
         (with-temp-buffer
           (insert original)
           (let ((other (current-buffer)))
             (with-current-buffer source
               (cl-letf (((symbol-function 'hottm-pg--read)
                          (lambda (&rest _) (set-buffer other) "chosen")))
                 (should-error (hottm-pg-insert-name) :type 'user-error))))
           (should (equal original (buffer-string)))))
       (should (equal original (buffer-string)))
       (let ((completing-read-function
              (lambda (&rest _) (save-excursion (insert "en_by_user")) "chosen")))
         (should-error (hottm-pg-insert-name) :type 'user-error)
         (should (string-suffix-p "unfold chosen_by_user." (buffer-string))))
       (should (equal state (hottm-pg-discovery-test--snapshot)))))))

(ert-deftest hottm-pg-discovery-preview-failure ()
  (hottm-pg-test--script
   "Definition chosen := O."
   (lambda ()
     (hottm-pg-test--input "unfold chos." "chos")
     (use-local-map (copy-keymap (current-local-map)))
     (local-set-key [f11] #'hottm-pg-insert-name)
     (let (previewed)
       (cl-letf (((symbol-function 'hottm-pg--name-page)
                  (lambda (&rest _) (setq previewed t) (error "No preview"))))
         (hottm-pg-test--literal hottm-pg--read
           (execute-kbd-macro (vconcat [f11] "en" (kbd "C-c ? RET")))))
       (should previewed)
       (should (string-suffix-p "unfold chosen." (buffer-string)))))))

(ert-deftest hottm-pg-discovery-ordinary ()
  (skip-unless (and noninteractive (executable-find "rocq")))
  (let* ((dir (make-temp-file "rocq-completion" t))
         (file (expand-file-name "Catalog.v" dir))
         (proof-query-file-save-when-activating-scripting nil))
    (unwind-protect
        (progn
          (with-temp-file file
            (insert "Module Left. Definition shared := nat. End Left.\n"
                    "Module Right. Definition shared := bool. End Right. Import Left.\n"
                    "Inductive Flag := mark.\nRecord Parcel := { contents : Flag }.\n"
                    "Definition hidden_in_search := Set.\nAdd Search Blacklist \"hidden_in_search\".\n"))
          (find-file file)
          (goto-char (point-max))
          (hottm-pg-discovery-test--process)
          (let* ((base (proof-unprocessed-begin))
                 (names (hottm-pg--discover 'hottm-pg-name)))
            (dolist (word '("Flag" "Flag_rect" "mark" "contents" "shared" "Right.shared"))
              (should (gethash word names)))
            (should-not (gethash "hidden_in_search" names))
            (should-not (eq names (hottm-pg--discover 'hottm-pg-name)))
            (should-not (gethash "airstep" (hottm-pg--discover 'hottm-pg-tactic)))
            (insert "Definition φ := Prop.\nLtac airstep x := exact x.\n"
                    "Tactic Notation \"joinair\" constr(x) \"with\" constr(y) := idtac.\n"
                    "From Ltac2 Require Import Ltac2.\n"
                    "Ltac2 airstep2 (_x : constr) := ().\n"
                    "Ltac2 Notation \"joinair2\" _x(constr) := ().\n"
                    "Section Here. Variable σ : Type. Let localType := σ.\n"
                    "Goal forall (shared : Type), shared -> shared.\n"
                    "Proof. intros shared h. pose (localValue := h).\n")
            (hottm-pg-discovery-test--process)
            (let ((before (hottm-pg-discovery-test--snapshot))
                  (goal (coq-query-result "Show")))
              (let ((live (hottm-pg--discover 'hottm-pg-name)))
                (dolist (word '("φ" "σ" "localType" "localValue" "h" "shared" "Catalog.Left.shared" "Right.shared"))
                  (should (gethash word live))))
              (let ((tactics (hottm-pg--discover 'hottm-pg-tactic)))
                (dolist (word '("airstep" "airstep2" "joinair" "joinair2" "apply" "rewrite"))
                  (should (gethash word tactics))))
              (hottm-pg-discovery-test--choose #'hottm-pg-insert-name 'hottm-pg-name "" "φ" "φ")
              (hottm-pg-discovery-test--choose #'hottm-pg-insert-tactic 'hottm-pg-tactic "airs" "airstep" "airstep")
              (let ((hottm-pg-command-entries '(("New alias" :insert "Local Definition " :annotation "File local"))))
                (hottm-pg-discovery-test--choose #'hottm-pg-insert-command 'hottm-pg-command
                                                 "New al" "New alias" "Local Definition "))
              (hottm-pg-discovery-test--choose #'hottm-pg-insert-command 'hottm-pg-command
                                               "Print Ass" "Print Assumptions" "Print Assumptions")
              (let ((contents (buffer-string)) (pos (point)) (tick (buffer-chars-modified-tick))
                    (completing-read-function (lambda (&rest _) (signal 'quit nil))))
                (should (eq 'cancelled (condition-case nil (hottm-pg-insert-name) (quit 'cancelled))))
                (should (equal contents (buffer-string)))
                (should (= tick (buffer-chars-modified-tick)))
                (should (= pos (point))))
              ;; A changed query generation does not change the editable target.
              (let ((completing-read-function
                     (lambda (&rest _)
                       (with-current-buffer proof-shell-buffer (hottm-pg--eldoc-input))
                       "φ")))
                (hottm-pg-insert-name)
                (should (eq (char-before) ?φ))
                (delete-char -1))
              (should (equal goal (coq-query-result "Show")))
              (should (equal before (hottm-pg-discovery-test--snapshot))))
            (insert "exact localValue. Qed. End Here.\n")
            (hottm-pg-discovery-test--process)
            (let ((closed (hottm-pg--discover 'hottm-pg-name)))
              (should-not (gethash "σ" closed))
              (should-not (gethash "localValue" closed))
              (should (gethash "φ" closed)))
            (goto-char (point-min))
            (should-error (hottm-pg-insert-name) :type 'user-error)
            (goto-char base)
            (proof-retract-until-point)
            (proof-shell-wait nil 30)
            (should-not (gethash "φ" (hottm-pg--discover 'hottm-pg-name)))
            (should-not (gethash "airstep" (hottm-pg--discover 'hottm-pg-tactic)))
            (delete-region (proof-unprocessed-begin) (point-max))
            (insert "\nSet Search Output Name Only.\nDefinition new_at_same_position := Prop.\n")
            (hottm-pg-discovery-test--process)
            (let ((previous (hottm-pg--discover 'hottm-pg-name)))
              (should (gethash "new_at_same_position" previous))
              (proof-shell-exit t)
              (goto-char (point-max))
              (hottm-pg-discovery-test--process)
              (let ((new (hottm-pg--discover 'hottm-pg-name)))
                (should-not (eq previous new))
                (should (gethash "new_at_same_position" new))))))
      (hottm-pg-discovery-test--close file)
      (delete-directory dir t))))

(ert-deftest hottm-pg-discovery-foundation ()
  (hottm-pg-test--script
   "From HoTTM Require Import Foundation."
   (lambda ()
     (insert "\nModule ATest. Definition twin := One. End ATest. Import ATest.\n"
             "Module BTest. Definition twin := Zero. End BTest.\n"
             "Add Search Blacklist \"FreshBlocked\". Definition FreshBlocked := One.\n"
             "Section Here. Variable σ : Type. Goal ∏ twin : Type, twin → twin.\n"
             "Proof. intros twin h.\n")
     (hottm-pg-discovery-test--process)
     (let* ((state (hottm-pg-discovery-test--snapshot))
            (start (float-time))
            (names (hottm-pg--discover 'hottm-pg-name))
            (cold (- (float-time) start))
            (warm (float-time)))
       (should-not (eq names (hottm-pg--discover 'hottm-pg-name)))
       (message "Foundation: %d spellings, %.4fs first, %.6fs fresh repeat"
                (hash-table-count names) cold (- (float-time) warm))
       (dolist (word '("FreshBlocked" "twin" "ATest.twin" "BTest.twin" "σ" "h" "RelatedPair.pred"
                       "RelatedPair.witness" "ReflexiveRelation.witness" "Zero_rect" "refl" "ua"))
         (should (gethash word names)))
       (let ((relation (gethash "pointwise_equality" names)))
         (should (equal (hottm-pg--item-full relation)
                        "HoTTM.Foundation.PointwiseEquality.PointwiseEquality.pointwise_equality"))
         (should (gethash "PtEq.unit" names))
         (should-not (gethash "Homotopy.unit" names))
         (should (gethash "PointwiseEquality.unit"
                          (hottm-pg--choices names 'hottm-pg-name "PointwiseEquality.un" nil))))
       (dolist (pair '(("EqQvr" . "EqualityQuiver") ("EqCat" . "EqualityCategory")
                       ("EqGrpd" . "EqualityGroupoid")))
         (let ((full (concat "HoTTM.Foundation.EqualityAlgebra." (cdr pair))))
           (dolist (word (list (car pair) (cdr pair)))
             (should (equal (hottm-pg--item-full (gethash word names)) full)))))
       (let* ((item (gethash "ReflexiveRelation.witness" names))
              (full (hottm-pg--item-full item)))
         (should (string-prefix-p "HoTTM.Foundation." full))
         (should (eq (gethash full (hottm-pg--choices names 'hottm-pg-name "" t)) item))
         (should-not (hottm-pg--item-signature item))
         (hottm-pg--affix (hottm-pg--view :source (current-buffer) :state (hottm-pg--state)
                                          :choices names :native t :start (point) :end (point))
                          '("ReflexiveRelation.witness"))
         (should (string-search "∏" (hottm-pg--item-signature item))))
       (dolist (word '("trocq" "trocq_path" "eq_elim?" "pathelim" "refine" "rewrite"))
         (should (gethash word (hottm-pg--discover 'hottm-pg-tactic))))
       (dolist (word '("Local Definition" "Local Notation" "Structure" "Inductive" "Inductive?" "CoInductive"
                       "Univalence Definition" "Print Assumptions" "Set Printing Universes"))
         (should (gethash word (hottm-pg--discover 'hottm-pg-command))))
       (let ((commands (hottm-pg--discover 'hottm-pg-command)))
         (dolist (word '("Class" "Record" "Variant"))
           (should-not (gethash word commands))))
       (hottm-pg-discovery-test--choose #'hottm-pg-insert-name 'hottm-pg-name
                                        "ReflexiveRelation.wit" "ReflexiveRelation.witness"
                                        "ReflexiveRelation.witness")
       (hottm-pg-discovery-test--choose #'hottm-pg-insert-name 'hottm-pg-name
                                        "HoTTM." "HoTTM.Foundation.Relation.ReflexiveRelation.witness"
                                        "HoTTM.Foundation.Relation.ReflexiveRelation.witness")
       (should (equal state (hottm-pg-discovery-test--snapshot)))))
   'foundation))

(ert-deftest hottm-pg-discovery-equality-alias-scope ()
  (hottm-pg-test--script
   "From HoTTM.Foundation Require Import EqualityAlgebra (EqualityQuiver)."
   (lambda ()
     (let ((names (hottm-pg--discover 'hottm-pg-name)))
       (should (gethash "EqualityQuiver" names))
       (dolist (word '("EqQvr" "EqCat" "EqGrpd")) (should-not (gethash word names))))
     (insert "\nImport EqualityAlgebra.\nLocal Notation EqCat := EqualityQuiver (only parsing).\n"
             "Goal ∏ EqQvr : Type, EqQvr → EqQvr. Proof. intros EqQvr t.\n")
     (hottm-pg-discovery-test--process)
     (let ((names (hottm-pg--discover 'hottm-pg-name)))
       (should (equal (hottm-pg--item-kind (gethash "EqQvr" names)) "variable"))
       (should-not (gethash "EqCat" names))
       (should (gethash "EqGrpd" names))))
   'foundation))

(ert-deftest hottm-pg-discovery-readable-types ()
  (let* ((signature "∏ (f : ∏ x : A, B x) (x : A), VeryLong.structure f x → VeryLong.structure f x")
         (brief (hottm-pg--abbreviate signature 26 "VeryLong")))
    (should (equal brief "… → structure f x"))
    (should (equal signature (hottm-pg--abbreviate signature 100 "VeryLong")))
    (dolist (width '(8 18 30 45 60))
      (should (<= (string-width (hottm-pg--abbreviate signature width "VeryLong")) width)))))

(provide 'hottm-pg-discovery-tests)
;;; hottm-pg-discovery-tests.el ends here
