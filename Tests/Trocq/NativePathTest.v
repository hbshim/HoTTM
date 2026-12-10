From Trocq Require Import Trocq.
Require Import HoTTM.Foundation.Equivalence HoTTM.Infra.Trocq.Bridge.
Print Assumptions equiv_to_param.

Section NativePathTransfer.
  Context (A B : Type) (e : A ≃ B).
  Local Definition source := A.
  Local Definition target := B.
  Local Definition relation : Param44.Rel source target := equiv_to_param e.
  Trocq Use relation.

  Definition native_path_transfer : ∏ (x y : source), x = y → x = y.
  Proof.
    ltac1:(trocq to (forall (x y : target), x = y → x = y)).
    exact (λ x y p ↦ p).
  Defined.
End NativePathTransfer.

Print Assumptions native_path_transfer.

From HoTTM.Tests.Trocq.Frozen Require Import DeMorgan.

Section RegisteredRefutation.
  Context (P : Type).
  Local Definition denied := (P + (P → 0)) → 0.
  Local Definition split := (P → 0) × ((P → 0) → 0).
  Local Definition empty_result := Zero.
  Local Definition domain_relation : Param44.Rel denied split :=
    equiv_to_param (split_refutation_equiv P (P → 0)).
  Local Definition result_relation : Param04.Rel empty_result empty_result :=
    Fun.toParamSym (id empty_result).
  Trocq Use domain_relation result_relation.

  Example refute_denial : denied → empty_result.
  Proof.
    ltac1:(trocq to (split → empty_result)).
    exact (λ h ↦ h.2 h.1).
  Defined.
End RegisteredRefutation.

Section EqualityTransfer.
  Context (A B : Type) (e : A ≃ B).

  Definition myEquality : A = B := ua e.
  Definition myRelation : Param44.Rel A B := id_to_param myEquality.
  Trocq Use myRelation.

  Example transfer_along_equality (b : B) : A.
  Proof. ltac1:(trocq to B). exact b. Defined.

  Example recovered_graph : myRelation = equiv_to_param e :=
    equiv_to_param_graph e.
End EqualityTransfer.

Example recover_given_path {A B : Type} (p : A = B) :
  relation_path (id_to_param p) = p := relation_path_section p.
