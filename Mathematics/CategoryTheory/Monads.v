(** * Monads, free arrows and algebras
    Mac Lane VI.1–5. Composition in the Kleisli category substitutes one
    free arrow into another. The two unit laws govern the two positions. *)
From HoTTM.Mathematics.CategoryTheory Require Export Adjunctions.
From HoTTM.Mathematics Require Import DependentSums.

Prod Inductive Monad (C : Category) :=
  functor : Functor C C;
  unit : NaturalTransformation (Functoriality.identity C) functor;
  multiplication : NaturalTransformation (Functoriality.compose functor functor) functor;
  left_unit : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (NaturalTransformation.component unit (QuiverMorphism.map0 functor x)) = Category.identity C (QuiverMorphism.map0 functor x);
  right_unit : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (QuiverMorphism.map1 functor (NaturalTransformation.component unit x)) = Category.identity C (QuiverMorphism.map0 functor x);
  assoc : ∏ x, Category.compose C (NaturalTransformation.component multiplication x)
    (NaturalTransformation.component multiplication (QuiverMorphism.map0 functor x)) =
    Category.compose C (NaturalTransformation.component multiplication x) (QuiverMorphism.map1 functor (NaturalTransformation.component multiplication x)).

Section MonadOfAnAdjunction.
  Context {C D : Category} {F : Functor C D} {G : Functor D C} (a : Adjunction F G).
  Local Notation T := (Functoriality.compose G F).
  Local Notation eps := (adjunction_counit_component a).
  Local Notation map0 := QuiverMorphism.map0.
  Local Notation map1 := QuiverMorphism.map1.

  Definition adjunction_multiplication : NaturalTransformation (Functoriality.compose T T) T.
  Proof.
    refine '(@NaturalTransformation.literal C C (Functoriality.compose T T) T
      {| component := λ x ↦ map1 G (eps (map0 F x)) |}).
    intros x y f. exact ((Functor.preserves_composition G _ _)⁻¹ ·
      ap (map1 G) (NaturalTransformation.naturality (adjunction_counit a) (map1 F f)) ·
      Functor.preserves_composition G _ _)%_eq.
  Defined.

  (** @math [2.5.50] Compose the right adjoint after the left. *)
  Definition monad_of_adjunction : Monad C.
  Proof.
    refine 'Monad.literal
      {| functor := T; unit := adjunction_unit a; multiplication := adjunction_multiplication |}.
    - intro x. exact (right_triangle a (map0 F x)).
    - intro x. exact ((Functor.preserves_composition G _ _)⁻¹ ·
        ap (map1 G) (left_triangle a x) · Functor.preserves_identity G _)%_eq.
    - intro x. exact ((Functor.preserves_composition G _ _)⁻¹ ·
        ap (map1 G) (NaturalTransformation.naturality (adjunction_counit a) (eps (map0 F x))) ·
        Functor.preserves_composition G _ _)%_eq.
  Defined.
End MonadOfAnAdjunction.

Module Kleisli.
Section Construction.
  Context {C : Category} (M : Monad C).
  Local Notation T := (Monad.functor M).
  Local Notation eta := (NaturalTransformation.component (Monad.unit M)).
  Local Notation mu := (NaturalTransformation.component (Monad.multiplication M)).
  Local Open Scope category_scope.

  Definition extend {x y : C} (f : QuiverH.Hom C x (QuiverMorphism.map0 T y)) :=
    mu y ∘ QuiverMorphism.map1 T f.

  Theorem extend_unit {x y : C} (f : QuiverH.Hom C x (QuiverMorphism.map0 T y)) : extend f ∘ eta x = f.
  Proof.
    exact (Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (NaturalTransformation.naturality (Monad.unit M) f) ·
      (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (Monad.left_unit M y) · Category.left_unit C f)%_eq.
  Defined.

  Theorem extend_multiplication {x y : C} (f : QuiverH.Hom C x (QuiverMorphism.map0 T y)) :
    extend f ∘ mu x = mu y ∘ QuiverMorphism.map1 T (extend f).
  Proof.
    exact (Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (NaturalTransformation.naturality (Monad.multiplication M) f) ·
      (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.map1 T (QuiverMorphism.map1 T f)) (Monad.assoc M y) ·
      Category.assoc C _ _ _ · ap (Category.compose C (mu y)) (Functor.preserves_composition T _ _)⁻¹)%_eq.
  Defined.

  Theorem extend_composite {x y z : C} (g : QuiverH.Hom C y (QuiverMorphism.map0 T z))
    (f : QuiverH.Hom C x (QuiverMorphism.map0 T y)) : extend (extend g ∘ f) = extend g ∘ extend f.
  Proof.
    change (mu z ∘ Functor.map1 T (extend g ∘ f) = extend g ∘ (mu y ∘ QuiverMorphism.map1 T f)).
    rewrite (Functor.preserves_composition T). rewrite <- (Category.assoc C (mu z)).
    change (@Functor.map1 C C T) with (@QuiverMorphism.map1 C C T).
    change (@Functor.map0 C C T) with (@QuiverMorphism.map0 C C T).
    rewrite <- (extend_multiplication g). apply Category.assoc.
  Defined.

  Definition category : Category.
  Proof.
    refine '(Category.literal
      {| Obj := (Category.Obj C);
         Hom := (λ x y : C ↦ Category.Hom C x (QuiverMorphism.map0 T y));
         identity := eta;
         compose := (λ x y z g f ↦ extend g ∘ f);
         left_unit := _;
         right_unit := _;
         assoc := _ |}).
    - intros x y f. exact (ap (λ k ↦ k ∘ f) (Monad.right_unit M y) · Category.left_unit C f)%_eq.
    - intros x y f. exact (extend_unit f).
    - intros a b c d h g f. exact (ap (λ k ↦ k ∘ f) (extend_composite h g) · Category.assoc C _ _ _)%_eq.
  Defined.

  Definition forgetful : Functor category C :=
    @Functor.literal category C
      {| map0 := (QuiverMorphism.map0 T);
         map1 := (λ x y f ↦ extend f);
         preserves_identity := (Monad.right_unit M);
         preserves_composition := (λ x y z g f ↦ extend_composite g f) |}.

  Definition free : Functor C category.
  Proof.
    refine '(@Functor.literal C category
      {| map0 := (id C)%function;
         map1 := (λ x y f ↦ eta y ∘ f);
         preserves_identity := _;
         preserves_composition := _ |}).
    - intro x. exact (Category.right_unit C (eta x)).
    - intros x y z g f. exact ((Category.assoc C _ _ _)⁻¹ ·
        ap (λ k ↦ k ∘ f) (extend_unit (eta z ∘ g))⁻¹ · Category.assoc C _ _ _)%_eq.
  Defined.

  Definition adjunction : Adjunction free forgetful.
  Proof.
    refine '(@Adjunction.literal C category free forgetful
      {| transpose := (λ x y ↦ id_equiv (QuiverH.Hom C x (QuiverMorphism.map0 T y)));
         natural_in_source := _;
         natural_in_target := _ |}).
    - intros w x y f g. exact ((Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (extend_unit g))%_eq.
    - intros x y z g h. exact (refl _).
  Defined.
End Construction.
End Kleisli.

Prod Inductive MonadAlgebra {C : Category} (M : Monad C) :=
  carrier : C;
  action : QuiverH.Hom C (QuiverMorphism.map0 (Monad.functor M) carrier) carrier;
  unit : Category.compose C action (NaturalTransformation.component (Monad.unit M) carrier) = Category.identity C carrier;
  assoc : Category.compose C action (NaturalTransformation.component (Monad.multiplication M) carrier) =
          Category.compose C action (QuiverMorphism.map1 (Monad.functor M) action).

Section Algebras.
  Context {C : Category} (M : Monad C).
  Local Notation T := (Monad.functor M).
  Local Notation eta := (NaturalTransformation.component (Monad.unit M)).
  Local Notation mu := (NaturalTransformation.component (Monad.multiplication M)).
  Local Open Scope category_scope.

  Definition free_algebra (x : C) : MonadAlgebra M :=
    @MonadAlgebra.literal C M
      {| carrier := (QuiverMorphism.map0 T x);
         action := (mu x);
         unit := (Monad.left_unit M x);
         assoc := (Monad.assoc M x) |}.

  Definition algebra_morphisms (a b : MonadAlgebra M) :=
    ∑ f : QuiverH.Hom C (MonadAlgebra.carrier a) (MonadAlgebra.carrier b),
      f ∘ MonadAlgebra.action a = MonadAlgebra.action b ∘ QuiverMorphism.map1 T f.

  Context (sets : has_hom_sets C).
  Local Lemma algebra_morphism_eq {a b} (f g : algebra_morphisms a b) (p : f.1 = g.1) : f = g.
  Proof. exact (Equiv.inverse (subtype_eq_equiv (λ k ↦ sets _ _ _ _) f g) p). Defined.

  Definition algebra_category : Category.
  Proof.
    refine 'Category.literal
      {| Obj := MonadAlgebra M;
         Hom := algebra_morphisms;
         identity := λ a ↦ (Category.identity C (MonadAlgebra.carrier a), _);
         compose := λ a b c g f ↦ (g.1 ∘ f.1, _) |}.
    - exact (Category.left_unit C _ · (Category.right_unit C _)⁻¹ ·
        ap (Category.compose C (MonadAlgebra.action a)) (Functor.preserves_identity T _)⁻¹)%_eq.
    - exact (Category.assoc C _ _ _ · ap (Category.compose C g.1) f.2 · (Category.assoc C _ _ _)⁻¹ ·
        ap (λ k ↦ k ∘ QuiverMorphism.map1 T f.1) g.2 · Category.assoc C _ _ _ ·
        ap (Category.compose C (MonadAlgebra.action c)) (Functor.preserves_composition T g.1 f.1)⁻¹)%_eq.
    - intros a b f. apply algebra_morphism_eq. exact (Category.left_unit C f.1).
    - intros a b f. apply algebra_morphism_eq. exact (Category.right_unit C f.1).
    - intros a b c d h g f. apply algebra_morphism_eq. exact (Category.assoc C h.1 g.1 f.1).
  Defined.

  (** @math [2.5.60] The free algebra represents maps from its generators. *)
  Theorem free_algebra_universal (x : C) (a : MonadAlgebra M) :
    algebra_morphisms (free_algebra x) a ≃ QuiverH.Hom C x (MonadAlgebra.carrier a).
  Proof.
    equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := λ h : algebra_morphisms (free_algebra x) a ↦ h.1 ∘ eta x;
      inverse := λ f ↦ (MonadAlgebra.action a ∘ QuiverMorphism.map1 T f, _) |}.
    - exact (Category.assoc C _ _ _ · ap (Category.compose C _) (NaturalTransformation.naturality (Monad.multiplication M) f) ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.map1 T (QuiverMorphism.map1 T f)) (MonadAlgebra.assoc a) ·
        Category.assoc C _ _ _ · ap (Category.compose C _) (Functor.preserves_composition T _ _)⁻¹)%_eq.
    - intro h. apply algebra_morphism_eq.
      exact ((Category.right_unit C h.1)⁻¹ · ap (Category.compose C h.1) (Monad.right_unit M x)⁻¹ ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ QuiverMorphism.map1 T (eta x)) h.2 · Category.assoc C _ _ _ ·
        ap (Category.compose C _) (Functor.preserves_composition T _ _)⁻¹)%_eq.
    - intro f. exact (Category.assoc C _ _ _ · ap (Category.compose C _) (NaturalTransformation.naturality (Monad.unit M) f) ·
        (Category.assoc C _ _ _)⁻¹ · ap (λ k ↦ k ∘ f) (MonadAlgebra.unit a) · Category.left_unit C f)%_eq.
  Defined.
End Algebras.
