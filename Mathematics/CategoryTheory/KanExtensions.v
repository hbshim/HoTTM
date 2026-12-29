(** * Kan extensions
    Mac Lane X.3, X.7. The comparison map is restriction followed by
    composition with the given transformation. *)
From HoTTM.Mathematics.CategoryTheory Require Export Adjunctions.

Definition is_left_kan_extension {A B D : Category} (K : Functor A B) (F : Functor A D) (L : Functor B D)
  (eta : NaturalTransformation F (Functoriality.compose L K)) :=
  ∏ H : Functor B D, is_equiv (λ b : NaturalTransformation L H ↦ Transformation.compose (Transformation.precompose K b) eta).

Definition is_right_kan_extension {A B D : Category} (K : Functor A B) (F : Functor A D) (R : Functor B D)
  (eps : NaturalTransformation (Functoriality.compose R K) F) :=
  ∏ H : Functor B D, is_equiv (λ b : NaturalTransformation H R ↦ Transformation.compose eps (Transformation.precompose K b)).

Section AlongALeftAdjoint.
  Context {A B D : Category} {K : Functor A B} {R : Functor B A} (a : Adjunction K R) (F : Functor A D).
  Local Notation eta := (adjunction_unit_component a).
  Local Notation eps := (adjunction_counit_component a).
  Local Notation L := (Functoriality.compose F R).
  Local Notation map0 := QuiverMorphism.map0.
  Local Notation map1 := QuiverMorphism.map1.
  Local Open Scope category_scope.

  Definition kan_unit_of_adjunction : NaturalTransformation F (Functoriality.compose L K).
  Proof.
    refine '(@NaturalTransformation.literal A D F (Functoriality.compose L K)
      {| component := λ x ↦ map1 F (eta x) |}).
    intros x y f. exact ((Functor.preserves_composition F _ _)⁻¹ ·
      ap (map1 F) (NaturalTransformation.naturality (adjunction_unit a) f) ·
      Functor.preserves_composition F _ _)%_eq.
  Defined.

  Context (H : Functor B D).
  Local Definition extend_transformation (b : NaturalTransformation F (Functoriality.compose H K)) :
    NaturalTransformation L H.
  Proof.
    refine '(@NaturalTransformation.literal B D L H
      {| component := λ y ↦ map1 H (eps y) ∘ NaturalTransformation.component b (map0 R y) |}).
    intros x y f. pose (c := NaturalTransformation.component b (map0 R x)).
    exact ((Category.assoc D _ _ _)⁻¹ ·
      ap (λ k ↦ k ∘ c) ((Functor.preserves_composition H _ _)⁻¹ ·
        ap (map1 H) (NaturalTransformation.naturality (adjunction_counit a) f) ·
        Functor.preserves_composition H _ _) ·
      Category.assoc D _ _ _ · ap (Category.compose D _) (NaturalTransformation.naturality b (map1 R f)) ·
      (Category.assoc D _ _ _)⁻¹)%_eq.
  Defined.

  Local Lemma extension_inverse (sets : has_hom_sets D) :
    QuasiInverse (λ b : NaturalTransformation L H ↦
      Transformation.compose (Transformation.precompose K b) kan_unit_of_adjunction).
  Proof.
    refine '{| QuasiInverse.inverse := extend_transformation |}.
    - intro b. apply (transformation_ext sets). intro y. apply Eq.inv.
      pose (c := NaturalTransformation.component b y).
      exact ((Category.assoc D _ _ _)⁻¹ ·
        ap (λ k ↦ k ∘ map1 F (eta (map0 R y))) (NaturalTransformation.naturality b (eps y)) ·
        Category.assoc D _ _ _ · ap (Category.compose D c)
          ((Functor.preserves_composition F _ _)⁻¹ · ap (map1 F) (right_triangle a y) ·
           Functor.preserves_identity F _) ·
        Category.right_unit D c)%_eq.
    - intro b. apply (transformation_ext sets). intro x.
      pose (c := NaturalTransformation.component b x).
      exact (Category.assoc D _ _ _ · ap (Category.compose D _) (NaturalTransformation.naturality b (eta x))⁻¹ ·
        (Category.assoc D _ _ _)⁻¹ · ap (λ k ↦ k ∘ c)
          ((Functor.preserves_composition H _ _)⁻¹ · ap (map1 H) (left_triangle a x) ·
           Functor.preserves_identity H _) ·
        Category.left_unit D c)%_eq.
  Defined.
End AlongALeftAdjoint.

(** If K ⊣ R, the left Kan extension of every F along K is FR. The
    formula applies after any postcomposition as well. *)
(** @math [2.5.40] For $K\dashv R$, extend $F$ along $K$ by $F R$. *)
Theorem left_kan_along_left_adjoint {A B D : Category} {K : Functor A B} {R : Functor B A}
  (a : Adjunction K R) (F : Functor A D) (sets : has_hom_sets D) :
  is_left_kan_extension K F (Functoriality.compose F R) (kan_unit_of_adjunction a F).
Proof.
  intro H. exact (quasi_inverse_to_half_adjoint _ (extension_inverse a F H sets)).
Defined.
