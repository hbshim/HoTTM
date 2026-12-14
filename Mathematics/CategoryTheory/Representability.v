(** * Representable functors and the Yoneda lemma
    Mac Lane III.1–2. HoTT Book §9.5. We use the covariant hom-functor
    first. Applying it to the opposite category gives the presheaf version. *)
From HoTTM.Mathematics.CategoryTheory Require Export FunctorCategories.
From HoTTM.Mathematics Require Import TruncatedTypes.

Section Yoneda.
  Context (C : Category) (sets : has_hom_sets C).
  Local Notation Hom := (IndexedQuiver.hom C).

  Definition covariant_hom (r : C) : Functor C set_category.
  Proof.
    refine '(@Functor.Build_Functor C set_category
      (@QuiverMorphism.Build_QuiverMorphism C set_category
        (λ x ↦ TruncatedType.Build_TruncatedType (trunc_index_S (trunc_index_S minus_two)) (Hom r x)
          (λ f g ↦ equality_is_contractible_of_prop (sets r x f g)))
        (λ x y f ↦ Category.compose C f)) _ _).
    - intro x. exact (funext_equiv _ _ (Category.left_unit C)).
    - intros x y z g f. exact (funext_equiv _ _ (Category.assoc C g f)).
  Defined.

  Context (r : C) (F : Functor C set_category).
  Local Notation Fr := (TruncatedType.carrier (QuiverMorphism.obj F r)).

  Definition yoneda_extension (a : Fr) : NaturalTransformation (covariant_hom r) F.
  Proof.
    refine '(@NaturalTransformation.Build_NaturalTransformation _ _ (covariant_hom r) F
      (λ x (k : Hom r x) ↦ QuiverMorphism.hom F k a) _).
    intros x y f. apply funext_equiv. intro k. exact (happly (Functor.compose F f k) a)⁻¹%_eq.
  Defined.

  (** Naturality at k : r → x recovers the value on k from the value on 1_r. *)
  Theorem yoneda : NaturalTransformation (covariant_hom r) F ≃ Fr.
  Proof.
    equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ a : NaturalTransformation (covariant_hom r) F ↦
      NaturalTransformation.component a r (Category.identity C r);
      QuasiInvertibleMap.inverse := yoneda_extension |}.
    - intro a. apply (transformation_ext set_category_has_hom_sets). intro x. apply funext_equiv. intro k.
      exact ((ap (NaturalTransformation.component a x) (Category.right_unit C k))⁻¹ ·
             (happly (NaturalTransformation.naturality a k) (Category.identity C r))⁻¹)%_eq.
    - intro a. exact (happly (Functor.identity F r) a).
  Defined.
End Yoneda.

(** Evaluation commutes with a change of functor and with a change of
    representing object. In the latter, precomposition reverses arrows. *)
Definition yoneda_natural_in_functor {C : Category} (sets : has_hom_sets C) (r : C)
  {F G : Functor C set_category} (b : NaturalTransformation F G)
  (a : NaturalTransformation (covariant_hom C sets r) F) :
  yoneda C sets r G (Transformation.compose b a) =
  NaturalTransformation.component b r (yoneda C sets r F a) := refl _.

Definition hom_precompose {C : Category} (sets : has_hom_sets C) {r s : C} (f : IndexedQuiver.hom C r s) :
  NaturalTransformation (covariant_hom C sets s) (covariant_hom C sets r) :=
  yoneda_extension C sets s (covariant_hom C sets r) f.

Theorem yoneda_natural_in_object {C : Category} (sets : has_hom_sets C) {r s : C}
  (F : Functor C set_category) (a : NaturalTransformation (covariant_hom C sets r) F)
  (f : IndexedQuiver.hom C r s) :
  yoneda C sets s F (Transformation.compose a (hom_precompose sets f)) =
  QuiverMorphism.hom F f (yoneda C sets r F a).
Proof.
  exact (ap (NaturalTransformation.component a s) (Category.left_unit C f) ·
         (ap (NaturalTransformation.component a s) (Category.right_unit C f))⁻¹ ·
         (happly (NaturalTransformation.naturality a f) (Category.identity C r))⁻¹)%_eq.
Defined.

Definition covariant_yoneda_embedding (C : Category) (sets : has_hom_sets C) :
  Functor (opposite_category C) (functor_category C set_category set_category_has_hom_sets).
Proof.
  refine '(@Functor.Build_Functor _ _
    (@QuiverMorphism.Build_QuiverMorphism (opposite_category C) (functor_category C set_category set_category_has_hom_sets)
      (covariant_hom C sets) (λ r s f ↦ hom_precompose sets f)) _ _).
  - intro r. apply (transformation_ext set_category_has_hom_sets). intro x. apply funext_equiv.
    intro k. exact (Category.right_unit C k).
  - intros r s t g f. apply (transformation_ext set_category_has_hom_sets). intro x. apply funext_equiv.
    intro k. exact (Category.assoc C k f g)⁻¹%_eq.
Defined.

Theorem covariant_yoneda_fully_faithful (C : Category) (sets : has_hom_sets C) :
  fully_faithful (covariant_yoneda_embedding C sets).
Proof.
  intros r s. apply (quasi_inverse_to_half_adjoint _).
  pose (e := yoneda C sets r (covariant_hom C sets s)).
  exact {| QuasiInverse.inverse := Equiv.map e; QuasiInverse.unit := λ f ↦ (Equiv.counit e f)⁻¹%_eq;
           QuasiInverse.counit := λ a ↦ (Equiv.unit e a)⁻¹%_eq |}.
Defined.

Definition presheaf_category (C : Category) :=
  functor_category (opposite_category C) set_category set_category_has_hom_sets.

(** The Yoneda embedding sends r to Hom(−,r). The covariant calculation
    on the opposite supplies its action, laws and full faithfulness. *)
Definition yoneda_embedding (C : Category) (sets : has_hom_sets C) : Functor C (presheaf_category C).
Proof.
  pose (Y := covariant_yoneda_embedding (opposite_category C) (λ x y ↦ sets y x)).
  exact (@Functor.Build_Functor C (presheaf_category C)
    (@QuiverMorphism.Build_QuiverMorphism C (presheaf_category C) (QuiverMorphism.obj Y) (λ x y f ↦ QuiverMorphism.hom Y f))
    (Functor.identity Y) (λ a b c g f ↦ Functor.compose Y g f)).
Defined.

Definition yoneda_fully_faithful (C : Category) (sets : has_hom_sets C) : fully_faithful (yoneda_embedding C sets) :=
  covariant_yoneda_fully_faithful (opposite_category C) (λ x y ↦ sets y x).

(** A universal element specifies a representing object and the element
    corresponding to its identity. Its images classify elements at every object. *)
Prod Inductive UniversalElement {C : Category} (F : Functor C set_category) := {
  obj : C;
  element : TruncatedType.carrier (QuiverMorphism.obj F obj);
  witness : ∏ x : C, is_equiv (λ f : IndexedQuiver.hom C obj x ↦ QuiverMorphism.hom F f element)
}.

Definition representation_of_universal_element {C : Category} (sets : has_hom_sets C)
  (F : Functor C set_category) (u : UniversalElement F) :
  NaturalIsomorphism set_category_has_hom_sets (covariant_hom C sets (UniversalElement.obj u)) F.
Proof.
  pose (i := λ x : C ↦ set_equiv_isomorphism (QuiverMorphism.obj (covariant_hom C sets (UniversalElement.obj u)) x) (QuiverMorphism.obj F x)
    (equiv_sigma_isequiv _ _ (_, UniversalElement.witness u x))).
  refine '(natural_iso_from_components set_category_has_hom_sets i _).
  intros x y f. exact (NaturalTransformation.naturality
    (yoneda_extension C sets _ F (UniversalElement.element u)) f).
Defined.
