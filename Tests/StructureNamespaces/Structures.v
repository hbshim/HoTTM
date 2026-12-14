From HoTTM.Foundation Require Import Equality.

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

Prod Inductive MixedFields {A : Type} [B : Type] (R : A → B → Type) := make {
  first : A;
  second : B;
  evidence : R first second
}.

Definition same_file_literal (A : Type) (x : A) : PointedRelation A :=
  PointedRelation.literal {| point := x; operation := λ _ _ ↦ One.One; property := λ _ ↦ One.pt |}.
