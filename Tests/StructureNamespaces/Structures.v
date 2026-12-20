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

Module Graphs.
  Prod Inductive Graph := { obj :> Type; hom : obj → obj → Type }.

  Module Manual.
    Inductive Manual (G H : Graph) := {
      obj : G → H;
      hom : ∏ x y : G, Graph.hom G x y → Graph.hom H (obj x) (obj y)
    }.
    Derive Structure Predicates Manual.
    Arguments obj {G H} _ _.
    Arguments hom {G H} _ {x y} _.
  End Manual.

  Module Morphism.
    Prod Inductive Morphism (G H : Graph) := {
      obj : G → H;
      hom {x y : G} : Graph.hom G x y → Graph.hom H (obj x) (obj y)
    }.
    Definition identity (G : Graph) : Morphism G G :=
      Morphism.literal {| obj := λ x ↦ x; hom := λ _ _ e ↦ e |}.
    Example explicit_identity (G : Graph) :
      @Morphism.literal G G {| hom := λ _ _ e ↦ e; obj := λ x ↦ x; |} =
      identity G := refl _.
    Example identity_arrow (G : Graph) {x y : G} (e : Graph.hom G x y) :
      hom (identity G) e = e := refl _.
  End Morphism.
  Fail Check Morphism.Morphism.obj.
  Export Morphism (Morphism).
End Graphs.

Module Fibre.
  Section Base.
    Universes i j. Constraint i < j.
    Context {A : Type@{i}} (B : A → Type@{j}).
    Section Index.
      Context (I : Type@{i}) (unused : A).
      Fail Prod Inductive Index := { element : A }.
      Prod Inductive Fibre := pack { base : A; value {k : I} : B base }.
      Example local_value (a : A) (f : I → B a) (k : I) :
        value (Index.literal {| base := a; value := f |}) (k := k) = f k := refl _.
    End Index.
    Example inner_discharge (I : Type@{i}) (a : A) (f : I → B a) (k : I) :
      value (pack I a f) (k := k) = f k := refl _.
    Example local_literal (I : Type@{i}) (a : A) (f : I → B a) :
      @Base.literal I {| base := a; value := f; |} = @pack I a f := refl _.
  End Base.
  Example outer_discharge {A} (B : A → Type) (I : Type) (a : A) :
    pred B I a = (I → B a) := refl _.
End Fibre.
Export Fibre (Fibre).

Prod Inductive MixedFields {A : Type} [B : Type] (R : A → B → Type) := make {
  first : A;
  second : B;
  evidence : R first second
}.

Definition same_file_literal (A : Type) (x : A) : PointedRelation A :=
  PointedRelation.literal {| point := x; operation := λ _ _ ↦ One; property := λ _ ↦ One.pt |}.
