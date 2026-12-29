(** * Hom-sets and categories of functors
    Mac Lane I.2 and II.4. HoTT Book §§9.1–9.2. *)
From HoTTM Require Export Foundation.
From HoTTM.Mathematics Require Import SetsAndEmbeddings TruncatedTypes.

Theorem isomorphisms_form_set {C : Category} (sets : has_hom_sets C) (x y : C) :
  is_set (Isomorphism C x y).
Proof.
  refine '(set_of_reflexive_prop_relation (λ i j : Isomorphism C x y ↦ Isomorphism.map i = Isomorphism.map j) _ _ _).
  - intro i. exact (refl _).
  - intros i j. exact (sets _ _ _ _).
  - exact (isomorphism_ext sets).
Defined.

Theorem univalent_objects_have_set_equalities {C : Category} (sets : has_hom_sets C)
  (u : categorically_univalent C) (x y : C) : is_set (x = y).
Proof.
  intros p q r s. apply (equiv_injective (equiv_ap_equiv (object_eq_equiv_iso u x y) p q)).
  apply (isomorphisms_form_set sets).
Defined.

Theorem functor_category_has_hom_sets (C D : Category) (sets : has_hom_sets D) :
  has_hom_sets (functor_category C D sets).
Proof.
  intros F G. refine '(set_of_reflexive_prop_relation (λ a b : NaturalTransformation F G ↦
    ∏ x, NaturalTransformation.component a x = NaturalTransformation.component b x) _ _ _).
  - intros a x. exact (refl _).
  - intros a b. exact (prop_valued_pi_is_prop (λ x ↦ sets _ _ _ _)).
  - exact (transformation_ext sets).
Defined.

Section FunctorUnivalence.
  Context (C D : Category) (sets : has_hom_sets D).
  Local Notation objects := (λ K : Functor C D ↦ QuiverMorphism.map0 K).

  (** After identifying the object functions, naturality at identity
      components identifies the arrow functions. Both functor laws then
      belong to propositions. Keep track of the original object equality. *)
  Local Lemma functor_eq_over_objects (F G : Functor C D) (p : objects F = objects G)
    (n : ∏ x y (f : QuiverH.Hom C x y),
      Category.compose D (QuiverMorphism.map1 G f) (Isomorphism.map (eq_to_iso (happly p x))) =
      Category.compose D (Isomorphism.map (eq_to_iso (happly p y))) (QuiverMorphism.map1 F f)) :
    ∑ e : F = G, ap objects e = p.
  Proof.
    destruct F as [a f fi fc]. destruct G as [b g gi gc].
    cbn in p. destruct p.
    assert (arrows : f = g).
    { apply funext_equiv. intro w. apply funext_equiv. intro v. apply funext_equiv. intro k.
      exact ((Category.left_unit D _)⁻¹ · (n w v k)⁻¹ · Category.right_unit D _)%_eq. }
    destruct arrows.
    destruct (prop_valued_pi_is_prop (λ x ↦ sets _ _ _ _) fi gi).
    destruct (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop (λ y ↦
      prop_valued_pi_is_prop (λ z ↦ prop_valued_pi_is_prop (λ h ↦
        prop_valued_pi_is_prop (λ k ↦ sets _ _ _ _))))) fc gc).
    exact (refl _, refl _).
  Defined.

  Local Lemma eq_to_iso_component {F G : Functor C D} (e : F = G) (x : C) :
    NaturalTransformation.component (Isomorphism.map (@eq_to_iso (functor_category C D sets) F G e)) x =
    Isomorphism.map (@eq_to_iso D _ _ (happly (ap objects e) x)).
  Proof. elim e using eq_rect. intro K. exact (refl _). Defined.

  (** @math [2.2.30] Univalence passes from the target with hom-sets to the functor category. *)
  Theorem functor_category_univalent (u : categorically_univalent D) :
    categorically_univalent (functor_category C D sets).
  Proof.
    apply univalence_from_iso_lifts. intros F G i.
    pose (h := λ x : C ↦ Equiv.inverse (object_eq_equiv_iso u _ _) (component_isomorphism i x)).
    pose (p := funext_equiv (objects F) (objects G) h).
    assert (at_object : ∏ x, eq_to_iso (happly p x) = component_isomorphism i x).
    { intro x. exact (ap (@eq_to_iso D _ _) (happly (happly_funext (objects F) h) x) ·
        Equiv.counit (object_eq_equiv_iso u _ _) (component_isomorphism i x))%_eq. }
    assert (e : ∑ e : F = G, ap objects e = p).
    { apply functor_eq_over_objects. intros x y f. rewrite (at_object x). rewrite (at_object y).
      exact (NaturalTransformation.naturality (Isomorphism.map i) f). }
    refine '(e.1, _). apply (isomorphism_ext (functor_category_has_hom_sets C D sets)).
    apply (@transformation_ext C D sets F G). intro x.
    exact (eq_to_iso_component e.1 x ·
      ap (λ q ↦ Isomorphism.map (@eq_to_iso D _ _ (happly q x))) e.2 ·
      ap Isomorphism.map (at_object x))%_eq.
  Defined.
End FunctorUnivalence.

(** The existing universe of 0-truncated types supplies the objects of Set. *)
Local Notation zero_level := (trunc_index_S (trunc_index_S minus_two)).
Definition set_category : Category :=
  Category.literal
    {| Obj := (TruncatedType zero_level);
       Hom := (λ A B ↦ TruncatedType.carrier A → TruncatedType.carrier B);
       identity := (λ A ↦ id (TruncatedType.carrier A));
       compose := (λ A B C g f ↦ g ∘ f);
       left_unit := (λ A B f ↦ refl f);
       right_unit := (λ A B f ↦ refl f);
       assoc := (λ A B C D h g f ↦ refl _) |}.

Theorem set_category_has_hom_sets : has_hom_sets set_category.
Proof.
  intros A B. cbn. apply forall_is_set. intro a. intros x y.
  exact (prop_of_eq_contr (TruncatedType.witness B x y)).
Defined.

Definition set_equiv_isomorphism (A B : set_category) :
  (TruncatedType.carrier A ≃ TruncatedType.carrier B) ≃ Isomorphism set_category A B.
Proof.
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := λ e ↦
    @Isomorphism.literal set_category A B
      {| map := (Equiv.map e);
         inverse := (Equiv.inverse e);
         left_inverse := (funext_equiv _ _ (λ x ↦ (Equiv.unit e x)⁻¹%_eq));
         right_inverse := (funext_equiv _ _ (Equiv.counit e)) |};
    inverse := λ i ↦ quasi_invertible_map_to_equiv
      QuasiInvertibleMap.literal {| map := Isomorphism.map i; inverse := Isomorphism.inverse i;
         unit := λ x ↦ (happly (Isomorphism.left_inverse i) x)⁻¹%_eq;
         counit := happly (Isomorphism.right_inverse i) |} |}.
  - intro e. apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (refl _).
  - intro i. apply (isomorphism_ext set_category_has_hom_sets). exact (refl _).
Defined.

(** @math [2.2.40] Bijections identify sets. *)
Theorem set_category_univalent : categorically_univalent set_category.
Proof.
  intros A B.
  assert (canonical : equiv_compose (trunc_type_univalence A B) (set_equiv_isomorphism A B)
                      ∼ @eq_to_iso set_category A B).
  { intro p. elim p using eq_rect. intro S.
    apply (isomorphism_ext set_category_has_hom_sets).
    pose (e := trunc_type_univalence S S).
    pose (at_identity := ((ap e (trunc_eq_identity S))⁻¹ · Equiv.counit e (id_equiv _))%_eq).
    exact (ap Equiv.map at_identity). }
  apply (quasi_inverse_to_half_adjoint _).
  exact (quasi_invertible_map_quasi_inverse (equiv_to_quasi_invertible_map
    (equiv_of_pt_eq (equiv_compose (trunc_type_univalence A B) (set_equiv_isomorphism A B)) _ canonical))).
Defined.
