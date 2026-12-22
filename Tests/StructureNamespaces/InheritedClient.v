From HoTTM.Foundation Require Import Categories.
From HoTTMNamespaceTests Require Import InheritedFields.

(* A fresh importing process sees only the effective public inventory. *)
Print Structure Additive.
Print Structure Aliases.LocalNames.LocalNames.
Print Structure Diagrams.Pointed.Pointed.
Print Structure Groupoid.
Print Structure Functor.
Print Structure Indices.Child.Child.
Print Structure Quiver.

Prod Inductive Marked := {
  additive :> Additive;
  mark : Obj;
  fixes : add mark zero = mark
}.
Prod Inductive NamedAgain := {
  additive {| Obj; sum ::= add; origin := zero; comm; right_unit; assoc; left_unit |} :> Additive;
  fixes : ∏ x : Obj, sum x origin = x
}.
Print Structure NamedAgain.
Fail Check NamedAgain.add.
Fail Check NamedAgain.mul.
Fail Check NamedAgain.origin.
Fail Check NamedAgain.add_pred.
Check NamedAgain.sum_pred.
Fail Prod Inductive OldName := {
  additive {| Obj; mul; zero; comm; right_unit; assoc; left_unit |} :> Additive
}.
Fail Prod Inductive ParentSlot := {
  additive {| Obj; add; zero; comm; right_unit; assoc; left_unit; monoid |} :> Additive
}.
Example unchanged (P : Marked) : Marked.add P = Monoid.mul P := refl _.
Example twice (P : NamedAgain) : NamedAgain.sum P = Monoid.mul P := refl _.
Example inherited_law (P : NamedAgain) : NamedAgain.comm P = Additive.comm P := refl _.

Module Maps.
  Local Notation map1 := QuiverMorphism.map1.
  Prod Inductive Endofunctor (C : Category) := {
    functor {| on_objects ::= map0; on_arrows := map1; identity; compose |} :> Functor C C;
    agrees : ∏ {x y : C} (f : Category.Hom C x y),
      on_arrows f = QuiverMorphism.map1 functor f
  }.
  Example objects (C : Category) (F : Endofunctor C) :
    Endofunctor.on_objects F = Functor.map0 F := refl _.
  Example arrows (C : Category) (F : Endofunctor C) :
    @Endofunctor.map1 C F = @map1 C C F := refl _.
  Fail Check Endofunctor.map0.
  Fail Check Endofunctor.on_arrows.
End Maps.

(* Both origin branches survive serialization and a further rename. *)
Print Structure RingLike.
Print Structure Shared.
Prod Inductive MarkedLoop := {
  shared {| base; point; loop ::= law; left; right; agrees; fixed |} :> Shared;
  mark : base
}.
Print Structure MarkedLoop.
Example inherited_loop (s : MarkedLoop) : Left.law s = Right.law s := refl _.
Example loop_name (s : MarkedLoop) : MarkedLoop.loop s = Right.law s := refl _.

Module SharedCategory.
  Declare Scope sharing_scope.
  Delimit Scope sharing_scope with share.
  Prod Inductive Data := {
    graph {| Obj; Hom |} :> QuiverH;
    category {| Obj; Hom; identity; comp := compose; left_unit; right_unit; assoc |} :> Category
      where "g '∘' f" := (comp g f) : sharing_scope;
    base : Obj;
    loop : Hom base base;
    fixed : (loop ∘ loop)%share = Category.compose category loop loop
  }.
  Example coherent (C : Data) : QuiverH.Hom (Data.graph C) = Category.Hom (Data.category C) := refl _.
  Fail Check Data.comp.
  Fail Check (λ (C : Data) ↦ (Data.loop C ∘ Data.loop C)%share).
  Section Levels.
    Universes i j. Constraint i < j.
    Example large (C : Data@{i j}) : QuiverH@{i j} := C.
    Example small (C : Data@{j i}) : Category@{j i} := C.
  End Levels.
End SharedCategory.
Module Renamed := SharedCategory.
Print Structure Renamed.Data.Data.
