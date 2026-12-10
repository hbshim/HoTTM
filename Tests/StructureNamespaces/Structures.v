From HoTTM.Foundation Require Import Equality.
From HoTTM.Infra Require Import Predicates.

Prod Inductive IdempotentFamily (I : Type) := pack {
  type :> Type;
  operation : I → type → type;
  property : ∏ (i : I) (x : type), operation i (operation i x) = operation i x
}.

Prod Inductive PointedRelation (A : Type) := pack {
  point : A;
  operation : A → A → Type;
  property : ∏ x : A, operation x x
}.

Module Families.
  Prod Inductive FibreMap {A : Type} (B : A → Type) := {
    apply_at {i : A} (x : B i) : B i
  }.
End Families.
