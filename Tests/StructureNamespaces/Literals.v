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
  Example ordinary_universes_record@{i} (A : Type@{i}) (x : A) :
    @Ordinary.literal@{i} A {| item := x |} = @box A x := refl _.
  Example ordinary_inferred_record@{i} (A : Type@{i}) (x : A) :
    Ordinary.literal@{i} {| item := x |} = @box A x := refl _.
End Ordinary.

Module Instances.
  Module Manual.
    Inductive Manual@{i j | i < j} {A : Type@{i}} (B : Type@{j}) := pack {
      key : A; value : B
    }.
    Derive Structure Predicates Manual.
  End Manual.
  Prod Inductive Automatic@{i j | i < j} {A : Type@{i}} (B : Type@{j}) := pack
    key : A; value : B.
  Module Alias := Manual.

  Section Levels.
    Universes i j k. Constraint i < j. Constraint j < k.
    Context (A B : Type@{i}) (x : A) (y : B).

    (* Both types fit below the requested levels. Compare elaborated terms
       before conversion or an expected result can identify fresh levels. *)
    Ltac2 Eval
      let raw := '(@Alias.pack@{j k} A B x y) in
      Control.assert_true (Constr.equal raw '(Alias.literal@{j k} {| value := y; key := x |}));
      Control.assert_true (Constr.equal raw '(@Manual.literal@{j k} _ B {| key := x; value := y |}));
      Control.assert_false (Constr.equal raw '(Manual.literal {| key := x; value := y |})).
    Ltac2 Eval
      let raw := '(@Automatic.pack@{j k} A B x y) in
      Control.assert_true (Constr.equal raw '(Automatic.literal@{j k} {| value := y; key := x |}));
      Control.assert_true (Constr.equal raw '(@Automatic.literal@{j k} A B {| key := x; value := y |}));
      Control.assert_false (Constr.equal raw '(@Automatic.literal A B {| key := x; value := y |})).
    Example annotated_missing (P : A → B → Type) (h : P x y) :
      @Explicit.MixedFields.literal@{i i k} _ _ P {| evidence := h |} =
      @Explicit.MixedFields.make@{i i k} A B P x y h := refl _.
    Example fills : @Manual.Manual@{j k} A B.
    Proof. refine '(@Manual.literal@{j k} A B {| key := x |}). exact y. Defined.
    Example filled : fills = @Manual.pack@{j k} A B x y := refl _.
    Fail Check @Manual.literal@{i} A B {| key := x; value := y |}.
    Fail Check Automatic.literal@{i j k} {| key := x; value := y |}.
    Fail Check Manual.literal@{k j} {| key := x; value := y |}.
    Fail Check @Automatic.literal@{j j} A B {| key := x; value := y |}.
    Fail Check Manual.literal@{i j} {| bad := x; value := y |}.
    Fail Check @Automatic.literal@{i j} A B {| key := x; key := x; value := y |}.
  End Levels.
End Instances.

(* The actual explicit owner arrives through a compiled library. *)
Definition identity (G : Quiver) : QuiverMorphism G G :=
  QuiverMorphism.literal
    {| map0 := id G;
       map1 := λ _ _ f ↦ f |}.
Example identity_computes (G : QuiverH) :
  identity G = QuiverMorphism.identity G := refl _.

(* Import a genuinely flat record. Even a well-typed parent must fail,
   regardless of label order, parameter syntax or omitted stored fields. *)
From HoTTMNamespaceTests Require Import FlatParents.
Import Generated.
Module Via := Shape.
Section FlatLabels.
  Context (A : Type) (H : EndoRelation A) (x : A) (Q : QuiverH).
  Example reordered : Shape.literal {| point := x; Hom := H; Obj := A |} =
    Shape.pack A H x := refl _.
  Example explicit_reordered : @Via.literal {| Hom := H; Obj := A; point := x |} =
    Shape.pack A H x := refl _.
  Example inferred_missing : Via.literal {| Hom := H; point := x |} = Shape.pack A H x := refl _.
  Example explicit_missing : @Shape.literal {| point := x; Hom := H |} = Shape.pack A H x := refl _.
  Fail Check Shape.literal {| graph := Q; Obj := A; Hom := H; point := x |}.
  Fail Check Shape.literal {| Obj := A; graph := Q; Hom := H; point := x |}.
  Fail Check Shape.literal {| Obj := A; Hom := H; point := x; graph := Q |}.
  Fail Check Shape.literal {| graph := One.pt; Obj := A; Hom := H; point := x |}.
  Fail Check Shape.literal {| Obj := A; graph := One.pt; Hom := H; point := x |}.
  Fail Check Shape.literal {| Obj := A; Hom := H; point := x; graph := One.pt |}.
  Fail Check @Shape.literal {| graph := Q; Obj := A; Hom := H; point := x |}.
  Fail Check @Shape.literal {| Obj := A; graph := Q; Hom := H; point := x |}.
  Fail Check @Shape.literal {| Obj := A; Hom := H; point := x; graph := Q |}.
  Fail Check @Shape.literal {| graph := One.pt; Obj := A; Hom := H; point := x |}.
  Fail Check @Shape.literal {| Obj := A; graph := One.pt; Hom := H; point := x |}.
  Fail Check @Shape.literal {| Obj := A; Hom := H; point := x; graph := One.pt |}.
  Fail Check Via.literal {| graph := Q; point := x |}.
  Fail Check @Via.literal {| graph := One.pt; point := x |}.
  Fail Check Via.literal {| unknown := Q; point := x |}.
  Fail Check @Via.literal {| point := x; unknown := Q |}.
  Fail Check Shape.literal {| Obj := A; point := x; point := x; Hom := H |}.
  Fail Check @Shape.literal {| Obj := A; point := x; point := x; Hom := H |}.
  Fail Check Tower.literal {| Vertex := A; edge := H |}.
  Fail Check @Tower.literal {| Obj := A; Hom := H |}.
  Fail Check @Tower.literal {| Vertex := A; edge := H |}.
  Fail Check Tower.literal {| Obj := A; Hom := H |}.
  Example stored (y : Q) : Stored.graph (Stored.literal {| pt := y; graph := Q |}) = Q := refl _.
  Example explicit_stored (y : Q) : Stored.graph (@Stored.literal {| graph := Q; pt := y |}) = Q := refl _.
  Example bundled (y : Q) : Bundled.graph (Bundled.literal {| graph := Q; pt := y |}) = Q := refl _.
  Example explicit_bundled (y : Q) : Bundled.graph (@Bundled.literal {| pt := y; graph := Q |}) = Q := refl _.
  Example coerced (s : Shape) : (s : QuiverH) = Shape.graph s := refl _.
  Example discharged_parent (P : QuiverH → Type) (s : Scoped P) : P s := Scoped.extra s.
  Example alias (s : Shape) : Via.graph s = Shape.graph s := refl _.
End FlatLabels.
