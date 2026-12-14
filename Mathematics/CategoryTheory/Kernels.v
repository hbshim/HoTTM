(** * Zero objects, kernels and cokernels
    Mac Lane I.5, III.4 and VIII.1. These arguments use pointed categories
    and equalizers. Additivity is unnecessary at this stage. *)
From HoTTM Require Export Foundation.
From HoTTM.Mathematics Require Import DependentSums.

Definition is_monomorphism {C : Category} {x y : C} (m : IndexedQuiver.hom C x y) :=
  ∏ (w : C) (a b : IndexedQuiver.hom C w x), Category.compose C m a = Category.compose C m b → a = b.
Definition is_epimorphism {C : Category} {x y : C} (e : IndexedQuiver.hom C x y) :=
  @is_monomorphism (opposite_category C) y x e.

Prod Inductive ZeroObject (C : Category) := {
  obj : C;
  initial : is_initial C obj;
  terminal : is_terminal C obj
}.
Arguments ZeroObject.obj {C} _.
Arguments ZeroObject.initial {C} _ _.
Arguments ZeroObject.terminal {C} _ _.

Section ZeroArrows.
  Context {C : Category} (z : ZeroObject C).
  Local Infix "∘" := (Category.compose C) : category_scope.
  Local Open Scope category_scope.

  Definition zero_morphism (x y : C) := (ZeroObject.initial z y).1 ∘ (ZeroObject.terminal z x).1.

  Theorem postcompose_zero {x y w : C} (f : IndexedQuiver.hom C y w) :
    f ∘ zero_morphism x y = zero_morphism x w.
  Proof.
    exact ((Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ (ZeroObject.terminal z x).1) ((ZeroObject.initial z w).2 _)⁻¹)%_eq.
  Defined.

  Theorem precompose_zero {x y w : C} (f : IndexedQuiver.hom C x y) :
    zero_morphism y w ∘ f = zero_morphism x w.
  Proof.
    exact (Category.assoc C _ _ _ · ap (Category.compose C _) ((ZeroObject.terminal z x).2 _)⁻¹)%_eq.
  Defined.
End ZeroArrows.

Prod Inductive Equalizer {C : Category} {x y : C} (f g : IndexedQuiver.hom C x y) := {
  obj : C;
  arrow : IndexedQuiver.hom C obj x;
  commutes : Category.compose C f arrow = Category.compose C g arrow;
  universal : ∏ (w : C) (h : IndexedQuiver.hom C w x), Category.compose C f h = Category.compose C g h →
    is_contractible (∑ u : IndexedQuiver.hom C w obj, Category.compose C arrow u = h)
}.
Arguments Equalizer.obj {C x y f g} _.
Arguments Equalizer.arrow {C x y f g} _.
Arguments Equalizer.commutes {C x y f g} _.
Arguments Equalizer.universal {C x y f g} _ _ _ _.

Theorem equalizer_monic {C : Category} {x y : C} {f g : IndexedQuiver.hom C x y} (e : Equalizer f g) :
  is_monomorphism (Equalizer.arrow e).
Proof.
  intros w a b p. pose (k := Equalizer.arrow e).
  pose (commutes := ((Category.assoc C f k a)⁻¹ · ap (λ h ↦ Category.compose C h a) (Equalizer.commutes e) · Category.assoc C g k a)%_eq).
  pose (factor := Equalizer.universal e w (Category.compose C k a) commutes).
  exact (ap Sig.pr1 ((factor.2 (a, refl _))⁻¹ · factor.2 (b, p⁻¹%_eq))%_eq).
Defined.

Definition Kernel {C : Category} (z : ZeroObject C) {x y : C} (f : IndexedQuiver.hom C x y) :=
  Equalizer f (zero_morphism z x y).
Definition Cokernel {C : Category} (z : ZeroObject C) {x y : C} (f : IndexedQuiver.hom C x y) :=
  @Equalizer (opposite_category C) y x f (zero_morphism z x y).

Definition cokernel_epic {C : Category} {z : ZeroObject C} {x y : C} {f : IndexedQuiver.hom C x y}
  (e : Cokernel z f) : @is_epimorphism C y (Equalizer.obj e) (Equalizer.arrow e) := equalizer_monic e.

Theorem kernel_of_monomorphism {C : Category} (sets : has_hom_sets C) (z : ZeroObject C)
  {x y : C} (f : IndexedQuiver.hom C x y) (mono : is_monomorphism f) : Kernel z f.
Proof.
  refine '(@Equalizer.Build_Equalizer C x y f (zero_morphism z x y) (ZeroObject.obj z) (ZeroObject.initial z x).1 _ _).
  - exact (((ZeroObject.initial z y).2 _)⁻¹ · (ZeroObject.initial z y).2 _)%_eq.
  - intros w h commutes.
    pose (zero := mono w h (zero_morphism z w x) (commutes · precompose_zero z h · (postcompose_zero z f)⁻¹)%_eq).
    refine '(((ZeroObject.terminal z w).1, zero⁻¹%_eq), _). intros [u q].
    apply (Equiv.inverse (subtype_eq_equiv (λ _ ↦ sets _ _ _ _) _ _)).
    exact ((ZeroObject.terminal z w).2 u).
Defined.
