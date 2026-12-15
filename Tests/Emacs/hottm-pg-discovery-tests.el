;;; hottm-pg-discovery-tests.el --- Live discovery and insertion  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)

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
            (should (eq names (hottm-pg--discover 'hottm-pg-name)))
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
              ;; A state transition must invalidate an in-progress selection.
              (let ((contents (buffer-string))
                    (completing-read-function
                     (lambda (&rest _)
                       (with-current-buffer proof-shell-buffer (hottm-pg--eldoc-input))
                       "φ")))
                (should-error (hottm-pg-insert-name) :type 'user-error)
                (should (equal contents (buffer-string))))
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
  (let* ((root (locate-dominating-file default-directory "Foundation/Quiver.v"))
         (file (and root (expand-file-name "Tests/Integration/HigherInductives.v" root)))
         (proof-query-file-save-when-activating-scripting nil))
    (skip-unless (and noninteractive file (file-readable-p file) (executable-find "rocq")))
    (unwind-protect
        (progn
          (find-file file)
          (goto-char (point-min)) (search-forward "Import Foundation.")
          (hottm-pg-discovery-test--process)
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
            (should (eq names (hottm-pg--discover 'hottm-pg-name)))
            (message "Foundation: %d spellings, %.4fs first, %.6fs cached"
                     (hash-table-count names) cold (- (float-time) warm))
            (dolist (word '("FreshBlocked" "twin" "ATest.twin" "BTest.twin" "σ" "h" "RelatedPair.pred"
                            "RelatedPair.witness" "ReflexiveRelation.witness" "Zero_rect" "refl" "ua"))
              (should (gethash word names)))
            (let* ((item (gethash "ReflexiveRelation.witness" names))
                   (full (hottm-pg--item-full item)))
              (should (string-prefix-p "HoTTM.Foundation." full))
              (should (eq (gethash full (hottm-pg--choices names 'hottm-pg-name "" t)) item))
              (should (string-search "∏" (hottm-pg--item-signature item))))
            (dolist (word '("trocq" "trocq_path" "eq_elim?" "pathelim" "refine" "rewrite"))
              (should (gethash word (hottm-pg--discover 'hottm-pg-tactic))))
            (dolist (word '("Local Definition" "Local Notation" "Prod Inductive" "Higher Inductive"
                            "Univalence Definition" "Print Assumptions" "Set Printing Universes"))
              (should (gethash word (hottm-pg--discover 'hottm-pg-command))))
            (hottm-pg-discovery-test--choose #'hottm-pg-insert-name 'hottm-pg-name
                                             "ReflexiveRelation.wit" "ReflexiveRelation.witness"
                                             "ReflexiveRelation.witness")
            (hottm-pg-discovery-test--choose #'hottm-pg-insert-name 'hottm-pg-name
                                             "HoTTM." "HoTTM.Foundation.Relation.ReflexiveRelation.witness"
                                             "HoTTM.Foundation.Relation.ReflexiveRelation.witness")
            (should (equal state (hottm-pg-discovery-test--snapshot)))))
      (hottm-pg-discovery-test--close file))))

(ert-deftest hottm-pg-discovery-readable-types ()
  (let* ((signature "∏ (f : ∏ x : A, B x) (x : A), VeryLong.structure f x → VeryLong.structure f x")
         (brief (hottm-pg--abbreviate signature 26 "VeryLong")))
    (should (equal brief "… → structure f x"))
    (should (equal signature (hottm-pg--abbreviate signature 100 "VeryLong")))
    (dolist (width '(8 18 30 45 60))
      (should (<= (string-width (hottm-pg--abbreviate signature width "VeryLong")) width)))))

(provide 'hottm-pg-discovery-tests)
;;; hottm-pg-discovery-tests.el ends here
