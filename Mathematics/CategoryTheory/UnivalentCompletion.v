(** * The univalent completion
    HoTT Book §§9.4, 9.9. The image of Yoneda has the inherited hom-sets.
    Its objects remember only the proposition of belonging to the image. *)
From HoTTM.Mathematics.CategoryTheory Require Export Representability Equivalences.
From HoTTM.Mathematics Require Import DependentSums.

Section FullSubcategory.
  Context (C : Category) (P : C → HProp).
  Definition full_subcategory := induce_category C (@Sig.pr1 C (λ x ↦ HProp.carrier (P x))).
  Local Notation inclusion := (induce_functor C (@Sig.pr1 C (λ x ↦ HProp.carrier (P x)))).

  Local Lemma full_subcategory_eq_to_iso {s t : full_subcategory} (p : s = t) :
    Isomorphism.map (eq_to_iso p) = Isomorphism.map (@eq_to_iso C _ _ (ap Sig.pr1 p)).
  Proof. elim p using eq_rect. intro s0. exact (refl _). Defined.

  Theorem full_subcategory_univalent (sets : has_hom_sets C) (u : categorically_univalent C) :
    categorically_univalent full_subcategory.
  Proof.
    apply univalence_from_iso_lifts. intros s t i.
    pose (e := object_eq_equiv_iso u s.1 t.1).
    pose (q := Equiv.inverse e (functor_isomorphism inclusion i)).
    pose (h := λ x ↦ HProp.witness (P x)).
    pose (p := Equiv.inverse (subtype_eq_equiv h s t) q).
    refine '(p, _). apply (isomorphism_ext (λ a b : full_subcategory ↦ sets a.1 b.1)).
    exact (full_subcategory_eq_to_iso p ·
      ap (λ r ↦ Isomorphism.map (@eq_to_iso C _ _ r)) (subtype_eq_base h q) ·
      ap Isomorphism.map (Equiv.counit e (functor_isomorphism inclusion i)))%_eq.
  Defined.
End FullSubcategory.

Section Completion.
  Context (C : Category) (sets : has_hom_sets C).
  Local Notation Y := (yoneda_embedding C sets).
  Local Notation presheaves := (presheaf_category C).

  (** @math [2.3.40] Take the full image of Yoneda in presheaves. *)
  Definition rezk_completion : Category := full_subcategory presheaves (image_pred (QuiverMorphism.map0 Y)).

  Definition completion_inclusion : Functor C rezk_completion :=
    @Functor.literal C rezk_completion
      {| map0 := corestrict_image (QuiverMorphism.map0 Y);
         map1 := λ x y f ↦ QuiverMorphism.map1 Y f;
         preserves_identity := Functor.preserves_identity Y;
         preserves_composition := λ x y z g f ↦ Functor.preserves_composition Y g f |}.

  Definition completion_has_hom_sets : has_hom_sets rezk_completion :=
    λ s t ↦ functor_category_has_hom_sets _ _ set_category_has_hom_sets s.1 t.1.

  (** @math [2.3.50] The Rezk completion identifies isomorphic objects by equality. *)
  Theorem completion_univalent : categorically_univalent rezk_completion.
  Proof.
    apply full_subcategory_univalent.
    - exact (functor_category_has_hom_sets _ _ set_category_has_hom_sets).
    - exact (functor_category_univalent _ _ set_category_has_hom_sets set_category_univalent).
  Defined.

  Definition completion_fully_faithful : fully_faithful completion_inclusion := yoneda_fully_faithful C sets.

  Theorem completion_essentially_surjective : essentially_surjective completion_inclusion.
  Proof.
    intro s. refine '(PropTrunc_rec prop_trunc_is_prop _ (corestrict_surjective (QuiverMorphism.map0 Y) s)).
    intros [x p]. exact (ptr (x, @eq_to_iso rezk_completion _ _ p)).
  Defined.
  Definition completion_of_univalent_category (u : categorically_univalent C) : CategoryEquivalence C rezk_completion :=
    equivalence_of_essential_surjectivity completion_inclusion completion_fully_faithful completion_has_hom_sets u
      completion_essentially_surjective.
End Completion.
