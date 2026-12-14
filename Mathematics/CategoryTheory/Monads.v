(** * Monads, free arrows and algebras
    Mac Lane VI.1–5. Composition in the Kleisli category substitutes one
    free arrow into another. The two unit laws govern the two positions. *)
From HoTTM.Mathematics.CategoryTheory Require Export Adjunctions.
From HoTTM.Mathematics Require Import DependentSums.

Prod Inductive Monad (C : Category) := {
  functor : Functor C C;
  unit : NaturalTransformation (Functoriality.identity C) functor;
  multiplication : NaturalTransformation (Functoriality.compose functor functor) functor;
  left_unit : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (NaturalTransformation.component unit (QuiverMorphism.obj functor x)) = Category.identity C (QuiverMorphism.obj functor x);
  right_unit : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (QuiverMorphism.hom functor (NaturalTransformation.component unit x)) = Category.identity C (QuiverMorphism.obj functor x);
  assoc : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (NaturalTransformation.component multiplication (QuiverMorphism.obj functor x)) =
    Category.compose C (NaturalTransformation.component multiplication x) (QuiverMorphism.hom functor (NaturalTransformation.component multiplication x))
}.
Arguments Monad.functor {C} _.
Arguments Monad.unit {C} _.
Arguments Monad.multiplication {C} _.
Arguments Monad.left_unit {C} _ _.
Arguments Monad.right_unit {C} _ _.
Arguments Monad.assoc {C} _ _.

Section MonadOfAnAdjunction.
  Context {C D : Category} {F : Functor C D} {G : Functor D C} (a : Adjunction F G).
  Local Notation T := (Functoriality.compose G F).
  Local Notation eps := (adjunction_counit_component a).

  Definition adjunction_multiplication : NaturalTransformation (Functoriality.compose T T) T.
  Proof.
    refine '(@NaturalTransformation.Build_NaturalTransformation C C (Functoriality.compose T T) T
      (λ x ↦ QuiverMorphism.hom G (eps (QuiverMorphism.obj F x))) _).
    intros x y f. exact ((Functor.compose G _ _)⁻¹ ·
      ap (QuiverMorphism.hom G) (NaturalTransformation.naturality (adjunction_counit a) (QuiverMorphism.hom F f)) ·
      Functor.compose G _ _)%_eq.
  Defined.

  Definition monad_of_adjunction : Monad C.
  Proof.
    refine '(@Monad.Build_Monad C T (adjunction_unit a) adjunction_multiplication _ _ _).
    - intro x. exact (right_triangle a (QuiverMorphism.obj F x)).
    - intro x. exact ((Functor.compose G _ _)⁻¹ · ap (QuiverMorphism.hom G) (left_triangle a x) · Functor.identity G _)%_eq.
    - intro x. exact ((Functor.compose G _ _)⁻¹ ·
        ap (QuiverMorphism.hom G) (NaturalTransformation.naturality (adjunction_counit a) (eps (QuiverMorphism.obj F x))) ·
        Functor.compose G _ _)%_eq.
  Defined.
End MonadOfAnAdjunction.

Module Kleisli.
Section Construction.
  Context {C : Category} (M : Monad C).
  Local Notation T := (Monad.functor M).
  Local Notation eta := (NaturalTransformation.component (Monad.unit M)).
  Local Notation mu := (NaturalTransformation.component (Monad.multiplication M)).
  Local Infix "∘" := (Category.compose C) : category_scope.
  Local Open Scope category_scope.

  Definition extend {x y : C} (f : IndexedQuiver.hom C x (QuiverMorphism.obj T y)) :=
    mu y ∘ QuiverMorphism.hom T f.

  Theorem extend_unit {x y : C} (f : IndexedQuiver.hom C x (QuiverMorphism.obj T y)) : extend f ∘ eta x = f.
  Proof.
    exact (Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (NaturalTransformation.naturality (Monad.unit M) f) ·
      (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (Monad.left_unit M y) · Category.left_unit C f)%_eq.
  Defined.

  Theorem extend_multiplication {x y : C} (f : IndexedQuiver.hom C x (QuiverMorphism.obj T y)) :
    extend f ∘ mu x = mu y ∘ QuiverMorphism.hom T (extend f).
  Proof.
    exact (Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (NaturalTransformation.naturality (Monad.multiplication M) f) ·
      (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.hom T (QuiverMorphism.hom T f)) (Monad.assoc M y) ·
      Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (Functor.compose T _ _)⁻¹)%_eq.
  Defined.

  Theorem extend_composite {x y z : C} (g : IndexedQuiver.hom C y (QuiverMorphism.obj T z))
    (f : IndexedQuiver.hom C x (QuiverMorphism.obj T y)) : extend (extend g ∘ f) = extend g ∘ extend f.
  Proof.
    change (mu z ∘ QuiverMorphism.hom T (extend g ∘ f) = extend g ∘ (mu y ∘ QuiverMorphism.hom T f)).
    rewrite (Functor.compose T). rewrite <- (Category.assoc C (mu z)).
    rewrite <- (extend_multiplication g). apply Category.assoc.
  Defined.

  Definition category : Category.
  Proof.
    refine '(@Category.Build_Category
      {| IndexedQuiver.obj := C; IndexedQuiver.hom := λ x y : C ↦ IndexedQuiver.hom C x (QuiverMorphism.obj T y) |}
      eta (λ x y z g f ↦ extend g ∘ f) _ _ _).
    - intros x y f. exact (ap (λ k ↦ k ∘ f) (Monad.right_unit M y) · Category.left_unit C f)%_eq.
    - intros x y f. exact (extend_unit f).
    - intros a b c d h g f. exact (ap (λ k ↦ k ∘ f) (extend_composite h g) · Category.assoc C _ _ _)%_eq.
  Defined.

  Definition forgetful : Functor category C :=
    @Functor.Build_Functor category C (@QuiverMorphism.Build_QuiverMorphism category C (QuiverMorphism.obj T) (λ x y f ↦ extend f))
      (Monad.right_unit M) (λ x y z g f ↦ extend_composite g f).

  Definition free : Functor C category.
  Proof.
    refine '(@Functor.Build_Functor C category (@QuiverMorphism.Build_QuiverMorphism C category (id C) (λ x y f ↦ eta y ∘ f)) _ _).
    - intro x. exact (Category.right_unit C (eta x)).
    - intros x y z g f. exact ((Category.assoc C _ _ _)⁻¹ ·
        ap (λ k ↦ k ∘ f) (extend_unit (eta z ∘ g))⁻¹ · Category.assoc C _ _ _)%_eq.
  Defined.

  Definition adjunction : Adjunction free forgetful.
  Proof.
    refine '(@Adjunction.Build_Adjunction C category free forgetful
      (λ x y ↦ id_equiv (IndexedQuiver.hom C x (QuiverMorphism.obj T y))) _ _).
    - intros w x y f g. exact ((Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (extend_unit g))%_eq.
    - intros x y z g h. exact (refl _).
  Defined.
End Construction.
End Kleisli.

Prod Inductive MonadAlgebra {C : Category} (M : Monad C) := {
  carrier : C;
  action : IndexedQuiver.hom C (QuiverMorphism.obj (Monad.functor M) carrier) carrier;
  unit : Category.compose C action (NaturalTransformation.component (Monad.unit M) carrier) = Category.identity C carrier;
  assoc : Category.compose C action (NaturalTransformation.component (Monad.multiplication M) carrier) =
          Category.compose C action (QuiverMorphism.hom (Monad.functor M) action)
}.
Arguments MonadAlgebra.carrier {C M} _.
Arguments MonadAlgebra.action {C M} _.
Arguments MonadAlgebra.unit {C M} _.
Arguments MonadAlgebra.assoc {C M} _.

Section Algebras.
  Context {C : Category} (M : Monad C).
  Local Notation T := (Monad.functor M).
  Local Notation eta := (NaturalTransformation.component (Monad.unit M)).
  Local Notation mu := (NaturalTransformation.component (Monad.multiplication M)).
  Local Infix "∘" := (Category.compose C) : category_scope.
  Local Open Scope category_scope.

  Definition free_algebra (x : C) : MonadAlgebra M :=
    @MonadAlgebra.Build_MonadAlgebra C M (QuiverMorphism.obj T x) (mu x) (Monad.left_unit M x) (Monad.assoc M x).

  Definition algebra_morphisms (a b : MonadAlgebra M) :=
    ∑ f : IndexedQuiver.hom C (MonadAlgebra.carrier a) (MonadAlgebra.carrier b),
      f ∘ MonadAlgebra.action a = MonadAlgebra.action b ∘ QuiverMorphism.hom T f.

  Context (sets : has_hom_sets C).
  Local Lemma algebra_morphism_eq {a b} (f g : algebra_morphisms a b) (p : f.1 = g.1) : f = g.
  Proof. exact (Equiv.inverse (subtype_eq_equiv (λ k ↦ sets _ _ _ _) f g) p). Defined.

  Definition algebra_category : Category.
  Proof.
    refine '(@Category.Build_Category {| IndexedQuiver.obj := MonadAlgebra M; IndexedQuiver.hom := algebra_morphisms |}
      (λ a ↦ (Category.identity C (MonadAlgebra.carrier a), _)) (λ a b c g f ↦ (g.1 ∘ f.1, _)) _ _ _).
    - exact (Category.left_unit C _ · (Category.right_unit C _)⁻¹ ·
        ap (Category.compose C (MonadAlgebra.action a)) (Functor.identity T _)⁻¹)%_eq.
    - exact (Category.assoc C _ _ _ · ap (Category.compose C g.1) f.2 · (Category.assoc C _ _ _)⁻¹ ·
        ap (λ k ↦ k ∘ QuiverMorphism.hom T f.1) g.2 · Category.assoc C _ _ _ ·
        ap (Category.compose C (MonadAlgebra.action c)) (Functor.compose T g.1 f.1)⁻¹)%_eq.
    - intros a b f. apply algebra_morphism_eq. exact (Category.left_unit C f.1).
    - intros a b f. apply algebra_morphism_eq. exact (Category.right_unit C f.1).
    - intros a b c d h g f. apply algebra_morphism_eq. exact (Category.assoc C h.1 g.1 f.1).
  Defined.

  Theorem free_algebra_universal (x : C) (a : MonadAlgebra M) :
    algebra_morphisms (free_algebra x) a ≃ IndexedQuiver.hom C x (MonadAlgebra.carrier a).
  Proof.
    equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ h : algebra_morphisms (free_algebra x) a ↦ h.1 ∘ eta x;
      QuasiInvertibleMap.inverse := λ f ↦ (MonadAlgebra.action a ∘ QuiverMorphism.hom T f, _) |}.
    - exact (Category.assoc C _ _ _ · ap (Category.compose C _) (NaturalTransformation.naturality (Monad.multiplication M) f) ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.hom T (QuiverMorphism.hom T f)) (MonadAlgebra.assoc a) ·
        Category.assoc C _ _ _ · ap (Category.compose C _) (Functor.compose T _ _)⁻¹)%_eq.
    - intro h. apply algebra_morphism_eq.
      exact ((Category.right_unit C h.1)⁻¹ · ap (Category.compose C h.1) (Monad.right_unit M x)⁻¹ ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.hom T (eta x)) h.2 · Category.assoc C _ _ _ ·
        ap (Category.compose C _) (Functor.compose T _ _)⁻¹)%_eq.
    - intro f. exact (Category.assoc C _ _ _ · ap (Category.compose C _) (NaturalTransformation.naturality (Monad.unit M) f) ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (MonadAlgebra.unit a) · Category.left_unit C f)%_eq.
  Defined.
End Algebras.
