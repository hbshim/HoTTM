(** * Limits of spaces and universal compactifications *)
From HoTTM.Mathematics.CategoryTheory Require Export TopologicalSpaces.
From HoTTM.Mathematics.CategoryTheory Require Import Limits Kernels Adjunctions.
From HoTTM.Mathematics.Topology Require Import BundledSpaces Compactifications.
From HoTTM.Mathematics Require Import TruncatedTypes SetsAndEmbeddings DependentSums.

Local Notation Top := topological_spaces.
Local Notation points := TopologicalSpace.carrier.
Local Notation leg a j := (NaturalTransformation.component (Sig.pr2 a) j) (only parsing).

Local Notation underlying := ContinuousMap.map.
Local Notation cont := ContinuousMap.witness.

(** The topology on compatible tuples is initial for the projections.
    The mediating map and its uniqueness come from the limit in sets. *)
Section InverseLimits.
  Context {J : Category} (F : Functor J Top).
  Let G := Functoriality.compose underlying_set_functor F.
  Let L := projection_cone G.
  Let Y (j : J) := QuiverMorphism.map0 F j.
  Let S (j : J) := topology (Y j).
  Let p (j : J) := leg L j.

  Definition inverse_limit_space : TopologicalSpace :=
    TopologicalSpace.literal {| carrier := TruncatedType.carrier L.1;
      carrier_set := λ x y ↦ prop_of_eq_contr (TruncatedType.witness L.1 x y);
      topology := initial_topology S p |}.

  Definition inverse_limit_cone : cones F.
  Proof.
    refine '(@Sig.pair _ _ inverse_limit_space _).
    refine '(@NaturalTransformation.literal J Top (constant_functor J Top inverse_limit_space) F
      {| component := λ j ↦ morphism (p j) (initial_maps_continuous S p j); naturality := _ |}).
    intros j k f. apply continuous_map_eq. exact (cone_commutes L f).
  Defined.

  (** @math [7.2.40] Compatible continuous coordinates give a map to the inverse limit. *)
  Definition inverse_limit_universal :
    is_limit F topological_spaces_have_hom_sets inverse_limit_cone.
  Proof.
    intro a. pose (c := limit_factorization G set_category_has_hom_sets (set_limit G)
      (map_cone underlying_set_functor a)).
    pose (f := c.1.1).
    assert (t : continuous (topology a.1) (topology inverse_limit_space) f).
    { apply ((initial_universal _ S p f).2). intro j.
      exact (transport (continuous (topology a.1) (S j)) (c.1.2 j)⁻¹%_eq (cont (leg a j))). }
    assert (e : ∏ j, Category.compose Top (leg inverse_limit_cone j) (morphism f t) = leg a j).
    { intro j. apply continuous_map_eq. exact (c.1.2 j). }
    refine '(@Sig.pair _ _ ((morphism f t),e) _). intros [g h].
    refine '(Equiv.inverse (subtype_eq_equiv _ _ _) _).
    - intro u. apply prop_valued_pi_is_prop. intro j.
      exact (topological_spaces_have_hom_sets _ _ _ _).
    - apply continuous_map_eq.
      exact (ap Sig.pr1 (c.2 (underlying g,λ j ↦ ap underlying (h j)))).
  Defined.

  (** @math [7.2.50] The forgetful functor to sets preserves limits of spaces. *)
  Definition forget_limit (l : cones F) (h : is_limit F topological_spaces_have_hom_sets l) :
    is_limit G set_category_has_hom_sets (map_cone underlying_set_functor l) :=
    @right_adjoint_preserves_limits J set_category Top discrete_space_functor underlying_set_functor
      discrete_space_adjunction F set_category_has_hom_sets topological_spaces_have_hom_sets l h.
End InverseLimits.

Definition hausdorff_spaces := induce_category Top HausdorffSpace.space.

(** @math [7.3.60] Dense image implies epimorphism among Hausdorff spaces. *)
Definition dense_epimorphism {X Y : hausdorff_spaces}
  (f : continuous_maps (HausdorffSpace.space X) (HausdorffSpace.space Y))
  (d : dense_range (HausdorffSpace.topology Y) (underlying f)) :
  @is_epimorphism hausdorff_spaces X Y f.
Proof.
  intros Z p q e. apply continuous_map_eq.
  exact (extension_unique (HausdorffSpace.carrier_set Z) d (HausdorffSpace.separation Z)
    (cont p) (cont q) (happly (ap underlying e))).
Defined.

Definition compact_hausdorff_inclusion := induce_functor Top forget_compact.

Section Extensions.
  Context {X : TopologicalSpace} {K : CompactHausdorffSpace} (i : continuous_maps X (forget_compact K)).
  (** @math [7.4.130] A universal arrow to the inclusion of compact Hausdorff spaces. No existence assertion. *)
  Definition universal_compactification :=
    @is_universal_arrow Top _ compact_hausdorff_inclusion X K i.

  (** @math [7.4.140] A map into a compact Hausdorff space extends uniquely across the universal arrow. *)
  Definition unique_extension (u : universal_compactification) (Y : CompactHausdorffSpace)
    (f : continuous_maps X (forget_compact Y)) :
    is_contractible (∑ g : continuous_maps (forget_compact K) (forget_compact Y), Category.compose Top g i = f) :=
    @universal_factorization Top _ compact_hausdorff_inclusion X K i u Y f.

  (** A merely existing extension already gives a universal arrow.
      Density makes the fiber a proposition, so no choice principle enters. *)
  (** @math [7.4.150] For a dense map into a compact Hausdorff space, mere extension into every such target suffices for universality. *)
  Definition universal_of_extensions (d : dense_range (topology (forget_compact K)) (underlying i))
    (ext : ∏ (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)),
      exists_merely (λ g : continuous_maps (forget_compact K) (forget_compact Y) ↦ underlying g ∘ underlying i ∼ underlying f)) :
    universal_compactification.
  Proof.
    intro Y. pose (p := λ g : continuous_maps (forget_compact K) (forget_compact Y) ↦ Category.compose Top g i).
    assert (inj : ∏ a b, p a = p b → a = b).
    { intros a b e. apply continuous_map_eq.
      exact (extension_unique (CompactHausdorffSpace.carrier_set Y) d (CompactHausdorffSpace.separation Y)
        (cont a) (cont b) (happly (ap underlying e))). }
    assert (lift : ∏ f : continuous_maps X (forget_compact Y), ∑ g, p g = f).
    { intro f. refine '(PropTrunc_rec _ _ (ext Y f)).
      - intros a b. refine '(Equiv.inverse (subtype_eq_equiv (λ g ↦ topological_spaces_have_hom_sets _ _ (p g) f) a b) _).
        exact (inj a.1 b.1 (a.2 · b.2⁻¹)%_eq).
      - intros [g h]. exact (@Sig.pair _ _ g (continuous_map_eq (p g) f (funext_equiv _ _ h))). }
    apply (quasi_inverse_to_half_adjoint p).
    refine '{| QuasiInverse.inverse := λ f ↦ (lift f).1; QuasiInverse.unit := _;
      QuasiInverse.counit := λ f ↦ (lift f).2 |}.
    intro g. exact (inj g _ (lift (p g)).2⁻¹%_eq).
  Defined.
End Extensions.
