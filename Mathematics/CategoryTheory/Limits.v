(** * Cones and limits
    Mac Lane III.3–5 and V.1. A cone includes its vertex. Limit cones
    are precisely the terminal objects of the category of cones. *)
From HoTTM.Mathematics.CategoryTheory Require Export FunctorCategories Adjunctions.
From HoTTM.Mathematics Require Import DependentSums SetsAndEmbeddings TruncatedTypes.

Definition constant_functor (J C : Category) (x : C) : Functor J C :=
  @Functor.literal J C
    {| map0 := (λ _ ↦ x);
       map1 := (λ _ _ _ ↦ Category.identity C x);
       preserves_identity := (λ _ ↦ refl _);
       preserves_composition := (λ _ _ _ _ _ ↦ (Category.left_unit C _)⁻¹%_eq) |}.

Section Cones.
  Context {J C : Category} (F : Functor J C).
  Definition cones := ∑ x : C, NaturalTransformation (constant_functor J C x) F.
  Local Notation leg c j := (NaturalTransformation.component (Sig.pr2 (c : cones)) j) (only parsing).
  Local Open Scope category_scope.

  Definition cone_morphisms (a b : cones) :=
    ∑ f : QuiverH.Hom C a.1 b.1, ∏ j : J, leg b j ∘ f = leg a j.

  Context (sets : has_hom_sets C).
  Local Lemma cone_morphism_eq {a b : cones} (f g : cone_morphisms a b) (p : f.1 = g.1) : f = g.
  Proof.
    exact (Equiv.inverse (subtype_eq_equiv (λ k ↦ prop_valued_pi_is_prop (λ j ↦ sets _ _ _ _)) f g) p).
  Defined.

  Definition cone_category : Category.
  Proof.
    refine '(Category.literal
      {| Obj := cones;
         Hom := cone_morphisms;
         identity := (λ a ↦ (Category.identity C a.1, λ j ↦ Category.right_unit C (leg a j)));
         compose := (λ a b c g f ↦ (g.1 ∘ f.1, λ j ↦ ((Category.assoc C (leg c j) g.1 f.1)⁻¹ ·
        ap (λ k ↦ k ∘ f.1) (g.2 j) · f.2 j)%_eq));
         left_unit := _;
         right_unit := _;
         assoc := _ |}).
    - intros a b f. apply cone_morphism_eq. exact (Category.left_unit C f.1).
    - intros a b f. apply cone_morphism_eq. exact (Category.right_unit C f.1).
    - intros a b c d h g f. apply cone_morphism_eq. exact (Category.assoc C h.1 g.1 f.1).
  Defined.

  Definition cone_category_has_hom_sets : has_hom_sets cone_category.
  Proof.
    intros a b. cbn. apply sigma_is_set.
    - exact (sets a.1 b.1).
    - intro f. apply prop_is_set. exact (prop_valued_pi_is_prop (λ j ↦ sets _ _ _ _)).
  Defined.

  (** @math [2.4.10] A limit cone is terminal among cones on the diagram. *)
  Definition is_limit (l : cones) := is_terminal cone_category l.
  Definition limits := TerminalObject cone_category.

  Definition limit_factorization {l : cones} (h : is_limit l) (a : cones) :
    is_contractible (∑ f : QuiverH.Hom C a.1 l.1, ∏ j : J, leg l j ∘ f = leg a j) := h a.

  (** @math [2.4.20] Apply `terminal_isomorphism` to limiting cones. *)
  Definition limit_isomorphism {a b : cones} (s : is_limit a) (t : is_limit b) :
    Isomorphism cone_category a b := terminal_isomorphism s t.

  (** An isomorphism of cones identifies their vertices in a univalent
      category. The leg equations identify the transported cone as well. *)
  Theorem cone_category_univalent (u : categorically_univalent C) : categorically_univalent cone_category.
  Proof.
    apply univalence_from_iso_lifts. intros a b i.
    pose (v := @Isomorphism.literal C a.1 b.1
      {| map := (Isomorphism.map i).1;
         inverse := (Isomorphism.inverse i).1;
         left_inverse := (ap Sig.pr1 (Isomorphism.left_inverse i));
         right_inverse := (ap Sig.pr1 (Isomorphism.right_inverse i)) |}).
    pose (e := object_eq_equiv_iso u a.1 b.1).
    assert (lift : ∑ p : a.1 = b.1, Isomorphism.map (@eq_to_iso C _ _ p) = (Isomorphism.map i).1).
    { exact (Equiv.inverse e v, ap Isomorphism.map (Equiv.counit e v)). }
    clear e v. destruct a as [x c]. destruct b as [y d]. destruct lift as [p arrow].
    cbn in p. destruct p.
    assert (legs : c = d).
    { apply (transformation_ext sets). intro j.
      exact (((Isomorphism.map i).2 j)⁻¹ ·
        ap (Category.compose C (NaturalTransformation.component d j)) arrow⁻¹ · Category.right_unit C _)%_eq. }
    destruct legs. refine '(refl _, _). apply (isomorphism_ext cone_category_has_hom_sets).
    apply cone_morphism_eq. exact arrow.
  Defined.

  Definition limits_form_prop (u : categorically_univalent C) : is_prop limits :=
    terminal_objects_form_prop (cone_category_univalent u).
End Cones.

Definition cone_commutes {J C : Category} {F : Functor J C} (a : cones F) {j k : J} (h : QuiverH.Hom J j k) :
  Category.compose C (QuiverMorphism.map1 F h) (NaturalTransformation.component a.2 j) = NaturalTransformation.component a.2 k :=
  (NaturalTransformation.naturality a.2 h · Category.right_unit C _)%_eq.

Definition map_cone {J C D : Category} (G : Functor C D) {F : Functor J C} (a : cones F) :
  cones (Functoriality.compose G F).
Proof.
  refine '(@Sig.pair _ _ (QuiverMorphism.map0 G a.1)
    (@NaturalTransformation.literal J D (constant_functor J D (QuiverMorphism.map0 G a.1))
      (Functoriality.compose G F) {| component := λ j ↦ QuiverMorphism.map1 G (NaturalTransformation.component a.2 j) |})).
  intros j k h. exact ((Functor.preserves_composition G _ _)⁻¹ ·
    ap (QuiverMorphism.map1 G) (cone_commutes a h) · (Category.right_unit D _)⁻¹)%_eq.
Defined.

(** Mac Lane V.5. A cone at x over GF transposes to a cone at Lx over F.
    Its unique factorization transposes back, including the leg equations. *)
Section Preservation.
  Context {J C D : Category} {L : Functor C D} {G : Functor D C} (adj : Adjunction L G)
    (F : Functor J D).
  Local Notation T := (Adjunction.transpose adj).
  Local Notation leg c j := (NaturalTransformation.component (Sig.pr2 c) j) (only parsing).

  Local Definition transpose_cone (a : cones (Functoriality.compose G F)) : cones F.
  Proof.
    refine '(@Sig.pair _ _ (QuiverMorphism.map0 L a.1) (@NaturalTransformation.literal _ _ (constant_functor J D (QuiverMorphism.map0 L a.1)) F
      {| component := (λ j ↦ Equiv.inverse (T a.1 _) (leg a j));
         naturality := _ |})).
    intros j k h. apply (equiv_injective (T a.1 _)).
    exact (Adjunction.natural_in_target adj _ (QuiverMorphism.map1 F h) ·
      ap (Category.compose C _) (Equiv.counit (T a.1 _) (leg a j)) · cone_commutes a h ·
      (Equiv.counit (T a.1 _) (leg a k))⁻¹ · (ap (T a.1 _) (Category.right_unit D _))⁻¹)%_eq.
  Defined.

  (** @math [2.5.30] Transpose the cone, factor, transpose back. *)
  Theorem right_adjoint_preserves_limits (sc : has_hom_sets C) (sd : has_hom_sets D)
    (l : cones F) (lim : is_limit F sd l) : is_limit (Functoriality.compose G F) sc (map_cone G l).
  Proof.
    intro a. pose (f := (lim (transpose_cone a)).1).
    refine '((T a.1 l.1 f.1, _), _).
    - intro j. exact ((Adjunction.natural_in_target adj f.1 (leg l j))⁻¹ · ap (T a.1 _) (f.2 j) ·
        Equiv.counit (T a.1 _) (leg a j))%_eq.
    - intros [g n]. refine '(cone_morphism_eq (Functoriality.compose G F) sc _ _ _).
      assert (back_legs : ∏ j, Category.compose D (leg l j) (Equiv.inverse (T a.1 l.1) g) = leg (transpose_cone a) j).
      { intro j. apply (equiv_injective (T a.1 _)).
        exact (Adjunction.natural_in_target adj _ (leg l j) · ap (Category.compose C _) (Equiv.counit (T a.1 l.1) g) ·
          n j · (Equiv.counit (T a.1 _) (leg a j))⁻¹)%_eq. }
      exact (ap (T a.1 l.1) (ap Sig.pr1 ((lim (transpose_cone a)).2 (Equiv.inverse (T a.1 l.1) g, back_legs))) ·
        Equiv.counit (T a.1 l.1) g)%_eq.
  Defined.
End Preservation.

(** A cocone in C is a cone in its opposite with the arrows of J reversed. *)
Definition colimits {J C : Category} (F : Functor J C) (sets : has_hom_sets C) :=
  limits (opposite_functor F) (λ x y ↦ sets y x).

(** Mac Lane V.2. The compatible tuples form the equalizer of the two
    maps from the object-indexed product to the arrow-indexed product. *)
Section LimitsOfSets.
  Context {J : Category} (F : Functor J set_category).
  Local Notation values := (λ j : J ↦ TruncatedType.carrier (QuiverMorphism.map0 F j)).
  Local Definition compatible (s : ∏ j, values j) :=
    ∏ (j k : J) (f : QuiverH.Hom J j k), QuiverMorphism.map1 F f (s j) = s k.
  Local Lemma compatible_is_prop (s : ∏ j, values j) : is_prop (compatible s).
  Proof.
    exact (prop_valued_pi_is_prop (λ j ↦ prop_valued_pi_is_prop (λ k ↦ prop_valued_pi_is_prop
      (λ f ↦ prop_of_eq_contr (TruncatedType.witness (QuiverMorphism.map0 F k) _ _))))).
  Defined.

  Definition compatible_tuples : set_category.
  Proof.
    refine '(@TruncatedType.literal (trunc_index_S (trunc_index_S minus_two))
      {| carrier := (∑ s : ∏ j, values j, compatible s);
         witness := _ |}).
    intros s t. apply equality_is_contractible_of_prop. refine '(sigma_is_set _ _ s t).
    - exact (forall_is_set (λ j x y ↦ prop_of_eq_contr (TruncatedType.witness (QuiverMorphism.map0 F j) x y))).
    - intro f. exact (prop_is_set (compatible_is_prop f)).
  Defined.

  Definition projection_cone : cones F.
  Proof.
    refine '(@Sig.pair _ _ compatible_tuples
      (@NaturalTransformation.literal J set_category (constant_functor J set_category compatible_tuples) F
        {| component := (λ j (s : TruncatedType.carrier compatible_tuples) ↦ s.1 j);
           naturality := _ |})).
    intros j k f. exact (funext_equiv _ _ (λ s : TruncatedType.carrier compatible_tuples ↦ s.2 j k f)).
  Defined.

  (** @math [2.4.30] Compatible tuples with coordinate projections. *)
  Theorem set_limit : is_limit F set_category_has_hom_sets projection_cone.
  Proof.
    intros [X c].
    pose (tuple := λ x : TruncatedType.carrier X ↦
      @Sig.pair _ compatible (λ j ↦ NaturalTransformation.component c j x)
        (λ j k f ↦ happly (NaturalTransformation.naturality c f) x)).
    refine '((tuple, λ j ↦ refl _), _). intros [g n].
    apply (cone_morphism_eq F set_category_has_hom_sets). refine '(funext_equiv _ _ _). intro x.
    apply (Equiv.inverse (subtype_eq_equiv compatible_is_prop _ _)). apply funext_equiv. intro j.
    exact (happly (n j) x)⁻¹%_eq.
  Defined.
End LimitsOfSets.
