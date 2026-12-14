From HoTTM.Foundation Require Import Equality.
From HoTTMNamespaceTests Require Import Public.

Prod Inductive HProp@{u} := pack {
  carrier :> Type@{u};
  witness : ∏ (x y : carrier), x = y
}.
Export (coercions) HProp.

Definition stored_witness (P : HProp) : HProp.pred (HProp.carrier P) := HProp.witness P.
Example carrier_computes (A : Type) (h : HProp.pred A) : HProp.carrier HProp.literal {| carrier := A; witness := h |} = A := refl _.
Example witness_computes (A : Type) (h : HProp.pred A) : HProp.witness HProp.literal {| carrier := A; witness := h |} = h := refl _.
Example condition_computes@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (HProp.pred@{u} A) (∏ (x y : A), x = y) := refl _.
Example cumulative@{u v | u < v} (P : HProp@{u}) : HProp@{v} := P.

(* All the dependencies of the last law are fixed by supplying the operation
   and its carrier. Both current outputs reduce to the very same family. *)
Example same_law@{i u k h | i <= k, u <= k, k < h} :
  @Equality.eq@{h} (∏ (I : Type@{i}) (X : Type@{u}), (I → X → X) → Type@{k})
    IdempotentFamily.operation_pred@{i u} IdempotentFamily.pred@{i u} := refl _.
Example idempotence_computes (I X : Type) (f : I → X → X) :
  IdempotentFamily.pred I X f = (∏ (i : I) (x : X), f i (f i x) = f i x) := refl _.

(* The point is independent of the relation and its reflexivity witness. *)
Module FieldTypes.
  Derive Admissibilities PointedRelation.
End FieldTypes.

Section PartialRelation.
  Context (A : Type) (R : A → A → Type) (h : ∏ x : A, R x x).
  Example intermediate_computes :
    PointedRelation.operation_pred A R = (∑ _ : A, ∏ x : A, R x x) := refl _.
  Example specified_final_computes : PointedRelation.pred A R h = A := refl _.
  Example final_condition_computes : FieldTypes.property_admissible A R = (∏ x : A, R x x) := refl _.
  Example stored_reflexivity (r : PointedRelation A) :
    FieldTypes.property_admissible A (PointedRelation.operation r) := PointedRelation.property r.
End PartialRelation.

Definition empty_relation (_ _ : 0) := 1.
Example empty_reflexive : FieldTypes.property_admissible 0 empty_relation := fun _ => One.pt.
Definition no_completion (w : PointedRelation.operation_pred 0 empty_relation) : 0 := w.1.
Definition no_pointed_empty (r : PointedRelation 0) : 0 := PointedRelation.point r.
