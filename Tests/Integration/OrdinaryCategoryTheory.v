From HoTTM.Mathematics Require Import CategoryTheory.
From HoTTM.Mathematics Require Import TruncatedTypes.

(** Closed universe instances distinguish the size of objects from hom size. *)
Section Sizes.
  Universes o h u v.
  Constraint u < v.
  Definition general_category (C : Category@{o h}) := has_hom_sets C.
  Definition sets_at_two_levels : Category@{v u} := set_category.
  Definition identity_computes (C : Category@{o h}) (x : C) :
    Isomorphism.map (@eq_to_iso C x x (refl x)) = Category.identity C x := refl _.
End Sizes.

Section Calculations.
  Context (C : Category) (sets : has_hom_sets C) (r : C) (F : Functor C set_category).
  Example yoneda_evaluates_at_identity (a : NaturalTransformation (covariant_hom C sets r) F) :
    yoneda C sets r F a = NaturalTransformation.component a r (Category.identity C r) := refl _.
  Example yoneda_inverse_evaluates (u : TruncatedType.carrier (QuiverMorphism.map0 F r)) (x : C) (f : QuiverH.Hom C r x) :
    NaturalTransformation.component (Equiv.inverse (yoneda C sets r F) u) x f = QuiverMorphism.map1 F f u := refl _.
  Example completion_at_object (x : C) :
    (QuiverMorphism.map0 (completion_inclusion C sets) x).1 = QuiverMorphism.map0 (yoneda_embedding C sets) x := refl _.
  Example induced_object_identity (D : Category) (s : has_hom_sets D) (u : categorically_univalent D) (K L : Functor C D) :
    (K = L) ≃ NaturalIsomorphism s K L := object_eq_equiv_iso (functor_category_univalent C D s u) K L.
End Calculations.

Example underlying_discrete (X : set_category) :
  TruncatedType.carrier (QuiverMorphism.map0 underlying_set_functor (QuiverMorphism.map0 discrete_space_functor X)) =
  TruncatedType.carrier X := refl _.

Check @right_adjoint_preserves_limits.
Check @set_limit.
Check @completion_of_univalent_category.
Check @kernel_of_monomorphism.
Check @Kleisli.adjunction.
Check @free_algebra_universal.
Check @left_kan_along_left_adjoint.

(** Form the limit before forgetting. The adjunction supplies its universal property in sets. *)
Section TopologicalLimitsClient.
  Context {J : Category} (F : Functor J topological_spaces).
  Example continuous_limit : is_limit F topological_spaces_have_hom_sets (inverse_limit_cone F) :=
    inverse_limit_universal F.
  Example underlying_limit : is_limit (Functoriality.compose underlying_set_functor F)
    set_category_has_hom_sets (map_cone underlying_set_functor (inverse_limit_cone F)) :=
    forget_limit F _ (inverse_limit_universal F).
End TopologicalLimitsClient.
