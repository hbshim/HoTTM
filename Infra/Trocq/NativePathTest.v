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
