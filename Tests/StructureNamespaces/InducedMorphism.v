From HoTTM.Foundation Require Import PointwiseEquality.

(* Keep this conversion check independent of the ongoing quiver development.
   In particular, the type of u alone cannot determine the source quiver. *)
Definition EndoRelation (A : Type) := A → A → Type.

Prod Inductive IndexedQuiver :=
  obj :> Type;
  hom : EndoRelation obj.

Definition induce_indexed_quiver {B : Type} (G : IndexedQuiver) (u : B → G) : IndexedQuiver :=
  IndexedQuiver.literal
    {| obj := B; hom := λ x y ↦ IndexedQuiver.hom G (u x) (u y) |}.

Module QuiverMorphism.
  Inductive QuiverMorphism (G H : IndexedQuiver) := {
    map0 : G → H;
    map1 : ∏ (x y : G), IndexedQuiver.hom G x y →
                         IndexedQuiver.hom H (map0 x) (map0 y)
  }.
  Derive Structure Predicates QuiverMorphism.
  Arguments map0 {G H} _ _.
  Arguments map1 {G H} _ {x y} _.

  Example identity_computes (G : IndexedQuiver) :
    @QuiverMorphism.literal G G {| map1 := λ _ _ f ↦ f; map0 := id G; |} =
    QuiverMorphism.literal {| map0 := id G; map1 := λ _ _ f ↦ f |} := refl _.
End QuiverMorphism.
Export QuiverMorphism (QuiverMorphism).

Definition induce_quiver_morphism {B : Type}
  (G : IndexedQuiver) (u : B → G)
  : QuiverMorphism (induce_indexed_quiver G u) G :=
  @QuiverMorphism.literal (induce_indexed_quiver G u) G
    {| map0 := u; map1 := (λ _ _ f ↦ f); |}.

Example induce_quiver_morphism_computes {B : Type} (G : IndexedQuiver) (u : B → G) :
  induce_quiver_morphism G u =
  @QuiverMorphism.Build_QuiverMorphism
    (induce_indexed_quiver G u) G u (λ _ _ f ↦ f) := refl _.

Example induced_arrow_computes {B : Type} (G : IndexedQuiver) (u : B → G)
    (x y : B) (f : IndexedQuiver.hom G (u x) (u y)) :
  QuiverMorphism.map1 (induce_quiver_morphism G u) f = f := refl _.
