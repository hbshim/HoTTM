From HoTTM.Foundation Require Import Categories.
Module Inheritance.
  Prod Inductive PointedCategory :=
    category :> Category;
    point : Obj;
    loop : Category.Hom category point point.
  Prod Inductive Nested :=
    #[unflatten] category :> Category;
    point : category.
  Fail Prod Inductive Conflict := q :> Quiver; Hom : Type.
  Fail Prod Inductive BadOptOut := #[unflatten] A :> Type.
  Inductive Ordinary := { ordinary_category :> Category; base : ordinary_category }.
  Example ordinary (C : Category) (x : C) : ordinary_category (Build_Ordinary C x) = C := refl _.
  Example nested (C : Category) (x : C) : Nested.category (Nested.Build_Nested C x) = C := refl _.
  Section Variables.
    Context (C : Category) (x y : C) (f : Category.Hom C x y).
    Local Notation "'id' C" := (Category.identity C) : category_scope.
    Example identity : (id C x)%cat = Category.identity C x := refl _.
    Example identity_objects : Functor.map0 (Functoriality.identity C) = id C := refl _.
    Example left : (id C y ∘ f = f)%cat := Category.left_unit C f.
    Example right : (f ∘ id C x = f)%cat := Category.right_unit C f.
    Example carrier : QuiverH.Obj C = Category.Obj C := refl _.
    Example arrows : QuiverH.Hom C = Category.Hom C := refl _.
    Example literal : PointedCategory :=
      PointedCategory.literal {| Obj := Category.Obj C; Hom := Category.Hom C;
        identity := Category.identity C; compose := @Category.compose C;
        left_unit := @Category.left_unit C; right_unit := @Category.right_unit C;
        assoc := @Category.assoc C; point := x; loop := (id C x)%cat |}.
    Example explicit_literal : PointedCategory :=
      @PointedCategory.literal {| Obj := Category.Obj C; Hom := Category.Hom C;
        identity := Category.identity C; compose := @Category.compose C;
        left_unit := @Category.left_unit C; right_unit := @Category.right_unit C;
        assoc := @Category.assoc C; point := x; loop := (id C x)%cat |}.
    Example pointed : PointedCategory.point literal = x := refl _.
    Context (G : Groupoid) (a b c : G) (g : Groupoid.Hom G b c) (h : Groupoid.Hom G a b).
    Example indirect : QuiverH.Obj (Groupoid.category G) = Groupoid.Obj G := refl _.
    Example inherited : Category.Hom G = Groupoid.Hom G := refl _.
    Example implicit : Groupoid.compose G g h = Category.compose G g h := refl _.
    Local Open Scope category_scope.
    Example inverse_arrow : (h⁻¹)%grpd = Groupoid.inverse G h := refl _.
    Example inverse_path (p : a = b) : (p⁻¹)%eq = Eq.inv p := refl _.
    Example identity_function : (id C)%function x = x := refl _.
    Context (F : Functor C C).
    Example maps : Functor.map1 F f = QuiverMorphism.map1 F f := refl _.
    Example maps_identity : Functor.map1 F (id C x) = id C (Functor.map0 F x) :=
      Functor.preserves_identity F x.
    Example maps_composition (z : C) (k : Category.Hom C y z) :
      Functor.map1 F (k ∘ f) = Functor.map1 F k ∘ Functor.map1 F f :=
      Functor.preserves_composition F k f.
  End Variables.
  Example quiver_pred (A : Type) : QuiverH.pred A = EndoRelation A := refl _.
  Example category_pred (A : Type) (H : EndoRelation A) :
    Category.Hom_pred A H =
      (∑ (i : ∏ x : A, H x x)
         (m : ∏ x y z : A, H y z → H x y → H x z)
         (_ : ∏ (x y : A) (f : H x y), m x y y (i y) f = f)
         (_ : ∏ (x y : A) (f : H x y), m x x y f (i x) = f),
         ∏ (a b c d : A) (h : H c d) (g : H b c) (f : H a b),
            m a b d (m b c d h g) f = m a c d h (m a b c g f)) := refl _.
  Section Independent.
    Universes i j. Constraint i < j.
    Example large_homs (C : Category@{i j}) : QuiverH@{i j} := C.
    Example large_objects (G : Groupoid@{j i}) : Category@{j i} := G.
  End Independent.
End Inheritance.

(* The argument i must remain free in the presence of the parent's own
   implicit index i. Exercise inferred, named and explicit parameters. *)
Module Parents.
  Prod Inductive Family {A : Type} (B : A → Type) :=
    pick {i : A} (x : B i) : B i;
    fixes : ∏ (i : A) (x : B i), pick x = x.
  Prod Inductive Child (i : Type) (B : i → Type) :=
    parent :> Family B;
    fixed : ∏ (j : i) (x : B j), Family.pick parent x = pick x.
  Prod Inductive Named (A : Type) (B : A → Type) :=
    parent :> Family (A:=A) B;
    extra : A.
  Prod Inductive Explicit (A : Type) (B : A → Type) :=
    parent :> @Family A B;
    extra : A.
  Example preserved (A : Type) (B : A → Type) (c : Child A B) (i : A) (x : B i) :
    Child.pick c x = Family.pick c x := refl _.
  Example named_pick (A : Type) (B : A → Type) (c : Named A B) (i : A) (x : B i) :
    Named.pick c x = Family.pick c x := refl _.
  Example explicit_pick (A : Type) (B : A → Type) (c : Explicit A B) (i : A) (x : B i) :
    Explicit.pick c x = Family.pick c x := refl _.
End Parents.

Module FixedParent.
  Definition fixed (C : Category) : CategoryStructure (Category.quiver C) :=
    @CategoryStructure.literal (Category.quiver C) {|
      identity := Category.identity C; compose := @Category.compose C;
      left_unit := @Category.left_unit C; right_unit := @Category.right_unit C;
      assoc := @Category.assoc C |}.
  Definition total (G : QuiverH) (s : CategoryStructure G) : Category :=
    Category.Build_Category (QuiverH.Obj G) (QuiverH.Hom G)
      (CategoryStructure.identity s) (@CategoryStructure.compose G s)
      (@CategoryStructure.left_unit G s) (@CategoryStructure.right_unit G s)
      (@CategoryStructure.assoc G s).
  Example law (C : Category) :
    @Category.assoc (total C (fixed C)) = @Category.assoc C := refl _.
  Example compose (C : Category) {x y z : C} (g : Category.Hom C y z) (f : Category.Hom C x y) :
    CategoryStructure.compose (fixed C) g f = Category.compose C g f := refl _.
  Prod Inductive Marked@{o h +} := pack
    graph :> QuiverH@{o h}; point : Obj; arrow : Hom point point.
  Section Levels.
    Universes i j. Constraint i < j.
    Check (MarkedStructure@{i j} : QuiverH@{i j} → Type@{j}).
    Check (MarkedStructure@{j i} : QuiverH@{j i} → Type@{j}).
    Check (fixed : ∏ C : Category@{i j}, CategoryStructure (Category.quiver C)).
    Check (fixed : ∏ C : Category@{j i}, CategoryStructure (Category.quiver C)).
  End Levels.
  Print Assumptions law.
  Fail Check Inheritance.NestedStructure.
  Fail Check CategoryStructureStructure.
  Prod Inductive Extended {A : Type} (B : A → Type) :=
    tag : A;
    family :> Parents.Family.Family B;
    agrees : ∏ x : B tag, Parents.Family.pick family x = pick x.
  Example dependent {A : Type} (B : A → Type) (P : Parents.Family.Family B) (a : A) :
    ExtendedStructure.tag (ExtendedStructure.Build_ExtendedStructure B P a
      (λ x ↦ refl (Parents.Family.pick P x))) = a := refl _.

  Definition TakenStructure := One.
  Prod Inductive Taken := q :> Quiver; point : Obj.
  Check Taken.point.
  Example intact : TakenStructure = One := refl _.
  Module ReservedStructure. Definition saved := One. End ReservedStructure.
  Prod Inductive Reserved := q :> Quiver; point : Obj.
  Check Reserved.point.
  Check ReservedStructure.saved.
  Prod Inductive Shadow := q :> Quiver; ShadowStructure : Obj.
  Check Shadow.ShadowStructure.
  Fail Check ShadowStructure.
  Prod Inductive Wrapper := q :> Quiver.
  Fail Check WrapperStructure.
  Prod Inductive DependentParent :=
    A : Type; B : A → Type; family :> Parents.Family.Family B; tag : A.
  Fail Check DependentParentStructure.
End FixedParent.
