From HoTTM Require Import Foundation.
Set Universe Polymorphism.

Section FirstTransfer.
  Context (A B:Type) (back: B → A).
  Local Definition from_B: (Param01.Rel A B) := mkParam01 back.
  Trocq Use from_B.
  Trocq Print Translations A.

  Definition first_transfer (b:B) : A.
  Proof.
    trocq to B.
    exact b.
  Defined.

  Definition inferred_transfer (b:B):A.
  Proof.
    trocq.
    exact b.
  Defined.

  Print first_transfer.
  Print inferred_transfer.

  Example first_computes (b:B): first_transfer b = back b.
  cbv. exact (refl (back b)). Defined.
End FirstTransfer.
Print Assumptions first_transfer.

Section ChooseTranslation.
  Context (A B C:Type) (fromB: B → A) (fromC: C → A).
  Local Definition via_B := mkParam01 fromB.
  Local Definition via_C := mkParam01 fromC.
  Trocq RelatedWith via_B via_B.
  Trocq RelatedWith via_C via_C.

  Definition choose_C (c:C): A.
  Proof. trocq with via_C. exact c. Defined.
End ChooseTranslation.

Section DeMorgan.
  Context (P : Type).
  Local Definition denied_choice := (P + (P → 0)) → 0.
  Local Definition two_refutations := (P → 0) × ((P → 0) → 0).
  Local Definition answer := Zero.

  Local Definition split_negation : Param44.Rel denied_choice two_refutations :=
    equiv_to_param (Logic.negated_coproduct_eq_product_of_negations_equiv P (P → 0)).
  Local Definition same_answer : Param04.Rel answer answer :=
    Fun.toParamSym (id answer).
  Local Definition same_answer' : Param40.Rel answer answer :=
    Fun.toParam (id answer).
  Trocq Use split_negation same_answer' same_answer.

  Definition refute_denial: denied_choice → answer.
  Proof.
    trocq to (two_refutations → answer).
    exact (λ h ↦ h.2 h.1).
  Defined.
End DeMorgan.

Section FixedCarriers.
  Context (I : Type) (X Y : I → Type) (i j : I) (e : X i ≃ Y j).
  Local Definition fixed_graph := equiv_to_param e.
  Trocq Use fixed_graph.

  Definition fixed_goal (p : ∏ y : Y j, y = y) : ∏ x : X i, x = x.
  Proof. trocq to (∏ y : Y j, y = y). exact p. Defined.

  Definition fixed_inverse (y : Y j) : X i.
  Proof.
    Fail trocq to (Y i).
    trocq to (Y j). exact y.
  Defined.
  Example fixed_inverse_computes (y : Y j) : fixed_inverse y = Equiv.inverse e y := refl _.
  Goal X j. Fail trocq to (Y j). Abort.
End FixedCarriers.
Trocq Audit fixed_goal Param01_forall Param01_paths fixed_graph.
