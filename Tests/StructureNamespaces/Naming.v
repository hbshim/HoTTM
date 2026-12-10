From HoTTM.Foundation Require Import Equality.
From HoTTM.Infra Require Import Predicates.
From HoTTMNamespaceTests Require Import Public.

(* An isolated two-field interface. Giving the condition once lets ordinary
   inductive syntax expose exactly the two projections and one predicate. *)
Definition ishProp@{u} (A : Type@{u}) := ∏ (x y : A), x = y.
Module hProp.
  Inductive hProp@{u} := pack {
    type :> Type@{u};
    isprop : ishProp type
  }.
End hProp.
Export hProp(hProp).
Export (coercions) hProp.

Definition stored_witness (P : hProp) : ishProp (hProp.type P) := hProp.isprop P.
Example carrier_computes (A : Type) (h : ishProp A) : hProp.type (hProp.pack A h) = A := refl _.
Example witness_computes (A : Type) (h : ishProp A) : hProp.isprop (hProp.pack A h) = h := refl _.
Example condition_computes@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (ishProp@{u} A) (∏ (x y : A), x = y) := refl _.
Example cumulative@{u v | u < v} (P : hProp@{u}) : hProp@{v} := P.

(* All the dependencies of the last law are fixed by supplying the operation
   and its carrier. Both current outputs reduce to the very same family. *)
Notation isIdempotentFamily := IdempotentFamily.property_pred.
Example same_law@{i u k h | i <= k, u <= k, k < h} :
  @Equality.eq@{h} (∏ (I : Type@{i}) (X : Type@{u}), (I → X → X) → Type@{k})
    IdempotentFamily.operation_pred@{i u} isIdempotentFamily@{i u} := refl _.
Example idempotence_computes (I X : Type) (f : I → X → X) :
  isIdempotentFamily I X f = (∏ (i : I) (x : X), f i (f i x) = f i x) := refl _.

(* The point is independent of the relation and of its reflexivity witness.
   The declared type of the final field is available in admissibility mode. *)
Module FieldTypes.
  Derive Admissibilities PointedRelation.
End FieldTypes.
Notation isReflexive := FieldTypes.property_admissible.

Section PartialRelation.
  Context (A : Type) (R : A → A → Type) (h : ∏ x : A, R x x).
  Example intermediate_computes :
    PointedRelation.operation_pred A R = (∑ _ : A, ∏ x : A, R x x) := refl _.
  Example specified_final_computes : PointedRelation.property_pred A R h = A := refl _.
  Example final_condition_computes : isReflexive A R = (∏ x : A, R x x) := refl _.
  Example stored_reflexivity (r : PointedRelation A) : isReflexive A (PointedRelation.operation r) :=
    PointedRelation.property r.
End PartialRelation.

Definition empty_relation (_ _ : 0) := 1.
Example empty_reflexive : isReflexive 0 empty_relation := fun _ => One.pt.
Definition no_completion (w : PointedRelation.operation_pred 0 empty_relation) : 0 := w.1.
Definition no_pointed_empty (r : PointedRelation 0) : 0 := PointedRelation.point r.
