From Trocq Require Import Trocq.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra.Trocq Require Import Bridge.
Set Universe Polymorphism.

Section FirstTransfer.
  Context (A B:Type) (back: B → A).
  Local Definition from_B: (Param01.Rel A B) := mkParam01 back.
  Trocq Use from_B.
  Trocq Print Translations A.

  Definition first_transfer (b:B) : A.
  Proof.
    ltac1:(trocq to B).
    exact b.
  Defined.

  Definition inferred_transfer (b:B):A.
  Proof.
    ltac1:(trocq).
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
  Proof. ltac1:(trocq with via_C). exact c. Defined.
End ChooseTranslation.

From HoTTM.Foundation Require Logic.

Section DeMorgan.
  Context (P : Type).
  Local Definition denied_choice := (P + (P → 0)) → 0.
  Local Definition two_refutations := (P → 0) × ((P → 0) → 0).
  Local Definition answer := Zero.

  Local Definition split_negation : Param44.Rel denied_choice two_refutations :=
    equiv_to_param (Logic.deMorgan_NegCoprod_equiv P (P → 0)).
  Local Definition same_answer : Param04.Rel answer answer :=
    Fun.toParamSym (id answer).
  Local Definition same_answer' : Param40.Rel answer answer :=
    Fun.toParam (id answer).
  Trocq Use split_negation same_answer' same_answer.

  Definition refute_denial: denied_choice → answer.
  Proof.
    ltac1:(trocq to (two_refutations → answer)).
    exact (λ h ↦ h.2 h.1).
  Defined.
End DeMorgan.
