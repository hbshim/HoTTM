;;; hottm-pg-native-tests.el --- Native transfer and HIT replay -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg)
(defvar proof-query-file-save-when-activating-scripting)

(ert-deftest hottm-pg-native-transfer-replay ()
  "Check the actual editor launcher, accepted boundary and loaded theories."
  (skip-unless (and noninteractive (getenv "HOTTM_PG_TEST_ROOT")))
  (let* ((root (file-name-as-directory (getenv "HOTTM_PG_TEST_ROOT")))
         (dir (make-temp-file (expand-file-name "PgNative" root) t))
         (file (expand-file-name "Test.v" dir))
         (script "From HoTTM.Infra Require Import TrocqHITTranslation.
Trocq Map Category.quiver as forget_graph.
Trocq Map Definition project : Category → QuiverH.
Proof. exact Category.quiver. Defined.
Trocq Print Graph project.
Definition section_zero := mkParam01 (λ _ : One ↦ Two.zero).
Trocq RelatedWith section_zero section_zero.
Definition chosen : Two.
Proof.
  trocq? to One with section_zero.
  trocq to One with section_zero.
  exact One.pt.
Defined.
Example chosen_computes : chosen = Two.zero := refl _.
Definition forget (c : Category) : QuiverH.
Proof.
  trocq_relation forget_graph in c as q.
  exact q.
Defined.
Example forget_computes : forget = Category.quiver := refl _.
Inductive Segment :=
  | west : Segment | east : Segment; seam : west = east.
Check Segment_rect_beta_seam.
From HoTTM.Mathematics Require Import HigherCells.
Inductive Hinge :=
  tip : Hinge;
  | a : tip = tip | b : tip = tip;
  | near : (a · b)%_eq = a | far : (a · b)%_eq = a;
  through : near = far.
Check Hinge_rect_beta_through.
Inductive JointLoop := base : JointLoop; turn : JointLoop → JointLoop → base = base.
Check JointLoop_rect_beta_turn.
Inductive Step (I : Type) (f : I → I) : I → Type :=
  at_i : ∏ i : I, Step I f i;
  spin : ∏ i : I, Step I f (f i) → at_i i = at_i i.
Check Step_rect_beta_spin.
Definition bundled_identity (P : Prop) : HProp := P.
Definition bundled_set (A : Set) : HSet := A.
Structure Supplied (A : Type) (x y : A) := given : x = y.
Check Supplied.given.
Inductive Span := | low : Span | high : Span; climb : low = high.
Check Span_rect_beta_climb.
Section Predicative.
  Universe u.
  Context (S : Set@{u}) (x y : S).
  Definition path_space : Prop@{u} := x = y.
End Predicative.
Inductive Toss := | heads : Toss | tails : Toss.
Derive Branches Toss.
Derive Decomposition Toss as TossLayer.
Check TossLayer.equality.
Check Branch Obligations.
Set Printing Universes.
Definition lowest@{u0 | 0 < u0} (X : Type@{0}) : Type@{u0} := X.
Check @eq_rect@{0 0}.
Check Prop@{0}.
Check Set@{0}.
Trocq Check Isolation.")
         (proof-query-file-save-when-activating-scripting nil))
    (unwind-protect
        (progn
          (with-temp-file file (insert script "\n"))
          (find-file file)
          (should hottm-pg--guarded-root)
          (goto-char (point-min))
          (search-forward "Trocq Check Isolation.")
          (let ((boundary (point)) first)
            (proof-assert-until-point)
            (proof-shell-wait)
            (setq first (get-buffer-process proof-shell-buffer))
            (should (process-live-p first))
            (goto-char (point-min))
            (search-forward "Set Printing Universes.")
            (let ((before (point)))
              (proof-retract-until-point)
              (proof-shell-wait)
              (should (= before (proof-unprocessed-begin))))
            (goto-char boundary)
            (proof-assert-until-point)
            (proof-shell-wait)
            (dotimes (i 2)
              (when (= i 1)
                (hottm-pg-restart-and-replay)
                (proof-shell-wait)
                (should-not (eq first (get-buffer-process proof-shell-buffer))))
              (ert-info ((format "Prover output %s" proof-shell-last-output))
                (should (= (proof-unprocessed-begin) boundary)))
              (let* ((session (hottm-pg--session))
                     (libs (hottm-pg--query session "Print Libraries"))
                     (plugins (hottm-pg--query session "Print ML Modules")))
                (should (string-match-p "Trocq\\.TrocqLtac2" libs))
                (should (string-match-p "HoTTM\\.transfer" plugins))
                (should (string-match-p "HoTTM\\.hits" plugins))
                (should (string-match-p "HoTTM\\.language" plugins))
                (should-not (string-match-p "Corelib\\.\\|elpi" (concat libs plugins)))
                ;; Check restart decisions without modifying the running
                ;; session record or any installed file.
                (let* ((record (process-get (get-buffer-process proof-shell-buffer) 'hottm-build))
                       (old (copy-hash-table record))
                       (archives (copy-hash-table (gethash "plugins" record))))
                  (should-not (hottm-pg--session-changes old record))
                  (puthash "elpi" "previous-installation" old)
                  (should (equal (hottm-pg--session-changes old record) "previous transfer backend"))
                  (remhash "elpi" old)
                  (should (gethash "HoTTM.transfer" archives))
                  (puthash "HoTTM.transfer" "changed-archive" archives)
                  (puthash "plugins" archives old)
                  (should (member "HoTTM.transfer" (hottm-pg--session-changes old record))))
                (should (string-match-p (regexp-quote "Type@{0}")
                                        (hottm-pg--query session "About lowest")))
                (should (string-match-p "forget_computes"
                                        (hottm-pg--query session "Check forget_computes")))
                (should (string-match-p "chosen_computes"
                                        (hottm-pg--query session "Check chosen_computes")))
                (should (string-match-p "Segment_rect_beta_seam"
                                        (hottm-pg--query session "Check Segment_rect_beta_seam")))))))
      (when (and (boundp 'proof-shell-buffer) (proof-shell-live-buffer)) (proof-shell-exit t))
      (when-let* ((buffer (find-buffer-visiting file))) (kill-buffer buffer))
      (delete-directory dir t))))

(provide 'hottm-pg-native-tests)
;;; hottm-pg-native-tests.el ends here
