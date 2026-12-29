(** * Equivalences of categories
    Mac Lane IV.4. HoTT Book §9.4. The representatives in a specified
    equivalence give a quasi-inverse without an appeal to choice. *)
From HoTTM Require Export Foundation.

Section FullyFaithful.
  Context {C D : Category} (F : Functor C D) (full : fully_faithful F).
  Definition hom_equiv (x y : C) := equiv_sigma_isequiv _ _ (@QuiverMorphism.map1 C D F x y, full x y).

  Definition hom_inverse_image {x y : C} (f : QuiverH.Hom D (QuiverMorphism.map0 F x) (QuiverMorphism.map0 F y)) :
    QuiverMorphism.map1 F (Equiv.inverse (hom_equiv x y) f) = f := Equiv.counit (hom_equiv x y) f.

  Definition lift_isomorphism {x y : C} (i : Isomorphism D (QuiverMorphism.map0 F x) (QuiverMorphism.map0 F y)) :
    Isomorphism C x y.
  Proof.
    refine 'Isomorphism.literal
      {| map := Equiv.inverse (hom_equiv x y) (Isomorphism.map i);
         inverse := Equiv.inverse (hom_equiv y x) (Isomorphism.inverse i) |}.
    - apply (equiv_injective (hom_equiv x x)). refine '((Functor.preserves_composition F _ _ · _)%_eq).
      change (@Functor.map1 C D F) with (@QuiverMorphism.map1 C D F).
      rewrite (hom_inverse_image (Isomorphism.map i)). rewrite (hom_inverse_image (Isomorphism.inverse i)).
      exact (Isomorphism.left_inverse i · (Functor.preserves_identity F x)⁻¹)%_eq.
    - apply (equiv_injective (hom_equiv y y)). refine '((Functor.preserves_composition F _ _ · _)%_eq).
      change (@Functor.map1 C D F) with (@QuiverMorphism.map1 C D F).
      rewrite (hom_inverse_image (Isomorphism.map i)). rewrite (hom_inverse_image (Isomorphism.inverse i)).
      exact (Isomorphism.right_inverse i · (Functor.preserves_identity F y)⁻¹)%_eq.
  Defined.
  (** Two comparisons to y determine an isomorphism between their sources.
      Lift it through F and use source univalence to identify the objects.
      The equation fixing the comparison then identifies the entire pair. *)
  Theorem representatives_form_prop (sets : has_hom_sets D) (u : categorically_univalent C) (y : D) :
    is_prop (∑ x : C, Isomorphism D (QuiverMorphism.map0 F x) y).
  Proof.
    intros [x i] [z j].
    assert (comparison : ∑ p : x = z, QuiverMorphism.map1 F (Isomorphism.map (eq_to_iso p)) =
      Category.compose D (Isomorphism.inverse j) (Isomorphism.map i)).
    { pose (k := lift_isomorphism (compose_isomorphism (inverse_isomorphism j) i)).
      pose (e := object_eq_equiv_iso u x z).
      exact (Equiv.inverse e k, (ap (λ t ↦ QuiverMorphism.map1 F (Isomorphism.map t)) (Equiv.counit e k) · hom_inverse_image _)%_eq). }
    destruct comparison as [p h]. destruct p. apply (ap (Sig.pair _)). apply (isomorphism_ext sets).
    exact ((Category.left_unit D _)⁻¹ · ap (λ k ↦ Category.compose D k (Isomorphism.map i)) (Isomorphism.right_inverse j)⁻¹ ·
      Category.assoc D _ _ _ · ap (Category.compose D (Isomorphism.map j)) (h⁻¹ · Functor.preserves_identity F _) ·
      Category.right_unit D _)%_eq.
  Defined.

  (** @math [2.2.20] Full faithfulness and essential surjectivity suffice with univalent source and hom-sets in the target. *)
  Definition equivalence_of_essential_surjectivity (sets : has_hom_sets D) (u : categorically_univalent C)
    (onto : essentially_surjective F) : CategoryEquivalence C D :=
    @CategoryEquivalence.literal C D
      {| functor := F;
         hom_equivalence := full;
         representative := (λ y ↦ PropTrunc_rec (representatives_form_prop sets u y) (id _) (onto y)) |}.
End FullyFaithful.

Section QuasiInverseFunctor.
  Context {C D : Category} (e : CategoryEquivalence C D).
  Local Notation F := (CategoryEquivalence.functor e).
  Local Notation E := (hom_equiv F (CategoryEquivalence.hom_equivalence e)).
  Local Notation R := (λ y ↦ (CategoryEquivalence.representative e y).1).
  Local Notation i := (λ y ↦ (CategoryEquivalence.representative e y).2).
  Local Open Scope category_scope.

  Local Definition inverse_arrow {x y : D} (f : QuiverH.Hom D x y) :=
    Equiv.inverse (E (R x) (R y)) (Isomorphism.inverse (i y) ∘ (f ∘ Isomorphism.map (i x))).

  Local Lemma comparison_square {x y : D} (f : QuiverH.Hom D x y) :
    Isomorphism.map (i y) ∘ QuiverMorphism.map1 F (inverse_arrow f) = f ∘ Isomorphism.map (i x).
  Proof.
    refine '((ap (Category.compose D (Isomorphism.map (i y))) (Equiv.counit (E _ _) _) · _)%_eq).
    rewrite <- (Category.assoc D). rewrite (Isomorphism.right_inverse (i y)). apply Category.left_unit.
  Defined.

  Definition quasi_inverse_functor : Functor D C.
  Proof.
    refine '(@Functor.literal D C {| map0 := R; map1 := λ x y f ↦ inverse_arrow f |}).
    - intro y. apply (equiv_injective (E _ _)). apply (cancel_isomorphism_left (i y)).
      refine '((comparison_square (Category.identity D y) · _)%_eq).
      change (Category.identity D y ∘ Isomorphism.map (i y) =
        Isomorphism.map (i y) ∘ Functor.map1 F (Category.identity C (R y))).
      rewrite (Functor.preserves_identity F). exact (Category.left_unit D _ · (Category.right_unit D _)⁻¹)%_eq.
    - intros x y z g f. apply (equiv_injective (E _ _)). apply (cancel_isomorphism_left (i z)).
      refine '((comparison_square (g ∘ f) · _)%_eq).
      change ((g ∘ f) ∘ Isomorphism.map (i x) = Isomorphism.map (i z) ∘ Functor.map1 F (Category.compose C (inverse_arrow g) (inverse_arrow f))).
      rewrite (Functor.preserves_composition F). rewrite <- (Category.assoc D (Isomorphism.map (i z))).
      change (@Functor.map1 C D F) with (@QuiverMorphism.map1 C D F).
      change (@Functor.map0 C D F) with (@QuiverMorphism.map0 C D F).
      rewrite (comparison_square g). rewrite (Category.assoc D g (Isomorphism.map (i y))).
      rewrite (comparison_square f). apply Category.assoc.
  Defined.

  Definition equivalence_counit (sets : has_hom_sets D) :
    NaturalIsomorphism sets (Functoriality.compose F quasi_inverse_functor) (Functoriality.identity D).
  Proof.
    apply (@natural_iso_from_components D D sets (Functoriality.compose F quasi_inverse_functor) (Functoriality.identity D) i).
    intros x y f. exact (comparison_square f)⁻¹%_eq.
  Defined.

  Definition equivalence_inverse_unit (sets : has_hom_sets C) :
    NaturalIsomorphism sets (Functoriality.compose quasi_inverse_functor F) (Functoriality.identity C).
  Proof.
    refine '(@natural_iso_from_components C C sets (Functoriality.compose quasi_inverse_functor F) (Functoriality.identity C)
      (λ x ↦ lift_isomorphism F (CategoryEquivalence.hom_equivalence e) (i (QuiverMorphism.map0 F x))) _).
    intros x y f. apply (equiv_injective (E _ _)).
    refine '((Functor.preserves_composition F _ _ · _ · (Functor.preserves_composition F _ _)⁻¹)%_eq).
    refine '((ap (Category.compose D (QuiverMorphism.map1 F f)) (Equiv.counit (E _ _) _) · _)%_eq).
    exact ((comparison_square (QuiverMorphism.map1 F f))⁻¹ ·
      ap (λ k ↦ k ∘ QuiverMorphism.map1 F (inverse_arrow (QuiverMorphism.map1 F f))) (Equiv.counit (E _ _) _)⁻¹)%_eq.
  Defined.
End QuasiInverseFunctor.
