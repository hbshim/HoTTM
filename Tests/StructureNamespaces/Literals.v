From HoTTM.Foundation Require Import Quiver.
From HoTTMNamespaceTests Require Import Public.

(* The explicit owner and the imported Prod Inductive have the same short
   name and labels. The first projection must select the right structure. *)
Module Explicit.
  Module MixedFields.
    Inductive MixedFields {A : Type} [B : Type] (R : A → B → Type) := make {
      first : A;
      second : B;
      evidence : R first second
    }.
    Derive Structure Predicates MixedFields.
    Arguments evidence {A B R} _.

    Definition pack {A B : Type} (R : A → B → Type) (x : A) (y : B) (h : R x y) :
      MixedFields R :=
      MixedFields.literal {| first := x; second := y; evidence := h |}.
  End MixedFields.
End Explicit.

Module Alias := Explicit.MixedFields.
Module Later.
  (* Re-derivation in another namespace preserves the original argument policy. *)
  Derive Structure Predicates MixedFields.MixedFields.
  Derive Completions MixedFields.MixedFields.
End Later.
Derive Completions Explicit.MixedFields.MixedFields.

Section Clients.
  Context {A B : Type} (R : A → B → Type) (x : A) (y : B) (h : R x y).
  Let manual : Alias.MixedFields R :=
    Explicit.MixedFields.literal {| evidence := h; second := y; first := x |}.
  Let automatic : MixedFields R :=
    MixedFields.literal {| first := x; second := y; evidence := h |}.
  Example alias_computes : Alias.literal {| evidence := h |} = manual := refl _.
  Example explicit_computes : manual = Alias.pack R x y h := refl _.
  Example projection_computes : Alias.evidence manual = h := refl _.
  Example automatic_computes : automatic = @MixedFields.make A B R x y h := refl _.
  Example manual_parameters :
    @Explicit.MixedFields.literal A B R {| evidence := h; second := y; first := x; |} =
    @Alias.make A B R x y h := refl _.
  Example alias_parameters : @Alias.literal _ _ R {| evidence := h |} = manual := refl _.
  Example automatic_parameters :
    @MixedFields.literal A B R {| evidence := h; first := x; second := y; |} =
    @MixedFields.make A B R x y h := refl _.
  Example omitted_fields : @MixedFields.literal A B R {| evidence := h |} = automatic := refl _.
  Definition with_obligation : MixedFields R.
  Proof.
    refine '(@MixedFields.literal A B R {| first := x; second := y; |}).
    exact h.
  Defined.
  Example nested_parameters :
    PointedRelation.point (@PointedRelation.literal (MixedFields R)
      {| point := @MixedFields.literal _ _ R {| evidence := h; |};
         operation _ _ := One; property _ := One.pt; |}) = with_obligation := refl _.
  Fail Definition swapped : MixedFields R := @MixedFields.literal B A R {| evidence := h |}.
  Example predicate_computes : Alias.pred R x y = MixedFields.pred R x y := refl _.
  Example completion_computes :
    first_completion A B R x = Later.first_completion R x := refl _.
  Fail Definition wrong_owner : MixedFields R := Alias.literal {| evidence := h |}.
End Clients.

Module Family.
  Section Fields.
    Context {A : Type} (B : A → Type).
    Inductive Family := { index : A; witness : B index }.
    Derive Structure Predicates Family.
    Definition pack (x : A) (y : B x) :=
      Family.Fields.literal {| index := x; witness := y |}.
  End Fields.
  Example discharged {A : Type} (B : A → Type) (x : A) (y : B x) :
    Family.literal {| index := x; witness := y |} = pack B x y := refl _.
  Example explicit_discharged {A : Type} (B : A → Type) (x : A) (y : B x) :
    @Family.literal A B {| witness := y; index := x; |} = @pack A B x y := refl _.
End Family.

Module Rejected.
  Inductive Rejected := { pred : One }.
  Fail Derive Structure Predicates Rejected.
  Fail Check Rejected.literal {| pred := One.pt |}.
  Fail Check @Rejected.literal {| pred := One.pt |}.
  Check {| Rejected.pred := One.pt |}.
End Rejected.

(* Ordinary explicit applications, including a function taking a record,
   remain available when the field has no registered owner. *)
Module Ordinary.
  Inductive Box (A : Type) := box { item : A }.
  Definition literal {A : Type} (b : Box A) := b.
  Example ordinary_application (A : Type) (x : A) :
    @Ordinary.literal A {| item := x |} = @box A x := refl _.
  Example ordinary_universes@{i} (A : Type@{i}) (x : A) :
    @Ordinary.literal@{i} A (@box A x) = @box A x := refl _.
End Ordinary.

(* The actual explicit owner arrives through a compiled library. *)
Definition identity (G : IndexedQuiver) : QuiverMorphism G G :=
  QuiverMorphism.literal
    {| map0 := id G;
       map1 := λ _ _ f ↦ f |}.
Example identity_computes (G : IndexedQuiver) :
  identity G = QuiverMorphism.identity G := refl _.
