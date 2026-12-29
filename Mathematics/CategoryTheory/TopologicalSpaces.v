(** * The category of spaces and the two adjoints of its forgetful functor *)
From HoTTM.Mathematics.CategoryTheory Require Import Adjunctions FunctorCategories.
From HoTTM.Mathematics.Topology Require Import SpaceIdentity.
From HoTTM.Mathematics Require Import TruncatedTypes SetsAndEmbeddings.

Local Notation points := TopologicalSpace.carrier.
Local Notation underlying := ContinuousMap.map.
Local Notation proof_of_continuity := ContinuousMap.witness.

Definition continuous_maps (X Y : TopologicalSpace) :=
  ContinuousMap (topology X) (topology Y).

Definition morphism {A B} {T : Topology A} {S : Topology B}
  (f : A → B) (c : continuous T S f) : ContinuousMap T S :=
  @ContinuousMap.literal A B T S {| map := f; witness := c |}.

Definition topological_spaces : Category.
Proof.
  refine '(Category.literal
    {| Obj := TopologicalSpace;
       Hom := continuous_maps;
       identity := (λ X ↦ morphism (id _) (continuous_id (topology X)));
       compose := (λ X Y Z g f ↦
         morphism (underlying g ∘ underlying f)
           (continuous_compose (proof_of_continuity f) (proof_of_continuity g)));
       left_unit := _;
       right_unit := _;
       assoc := _ |}).
  - intros X Y f. apply continuous_map_eq. exact (refl _).
  - intros X Y f. apply continuous_map_eq. exact (refl _).
  - intros W X Y Z h g f. apply continuous_map_eq. exact (refl _).
Defined.

Definition topological_spaces_have_hom_sets : has_hom_sets topological_spaces :=
  λ X Y ↦ continuous_maps_set (TopologicalSpace.carrier_set Y).

Definition underlying_set_functor : Functor topological_spaces set_category :=
  @Functor.literal topological_spaces set_category
    {| map0 := (λ X ↦ @TruncatedType.literal (trunc_index_S (trunc_index_S minus_two))
      {| carrier := (TopologicalSpace.carrier X);
         witness := (λ x y ↦ equality_is_contractible_of_prop (TopologicalSpace.carrier_set X x y)) |});
       map1 := (λ X Y f ↦ underlying f);
       preserves_identity := (λ X ↦ refl _);
       preserves_composition := (λ X Y Z g f ↦ refl _) |}.

Local Definition carrier_is_set (X : set_category) : is_set (TruncatedType.carrier X) :=
  λ x y ↦ prop_of_eq_contr (TruncatedType.witness X x y).

Definition discrete_space_functor : Functor set_category topological_spaces.
Proof.
  refine '(@Functor.literal set_category topological_spaces
    {| map0 := (λ X ↦ discrete_space _ (carrier_is_set X));
       map1 := (λ X Y f ↦ morphism (T := discrete _) (S := discrete _) f (λ V v ↦ One.pt));
       preserves_identity := _;
       preserves_composition := _ |}).
  - intro X. apply continuous_map_eq. exact (refl _).
  - intros X Y Z g f. apply continuous_map_eq. exact (refl _).
Defined.

(** @math [7.2.110] Discrete is left adjoint to forgetting topology. Every map out of a discrete space is continuous. *)
Definition discrete_space_adjunction : Adjunction discrete_space_functor underlying_set_functor.
Proof.
  refine '(@Adjunction.literal _ _ discrete_space_functor underlying_set_functor
    {| transpose := _;
       natural_in_source := _;
       natural_in_target := _ |}).
  - intros X Y. equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := underlying;
      inverse := λ f ↦ morphism (T := discrete _) (S := topology Y) f (λ V v ↦ One.pt) |}.
    + intro f. apply continuous_map_eq. exact (refl _).
    + intro f. exact (refl _).
  - intros W X Y f g. exact (refl _).
  - intros X Y Z g h. exact (refl _).
Defined.

Local Definition continuous_into_indiscrete (X : TopologicalSpace) {Y : set_category}
  (f : TopologicalSpace.carrier X → TruncatedType.carrier Y) : continuous (topology X) (indiscrete _) f :=
  λ V v ↦ indiscrete_coarsest (topology X) (preimage f V) (λ x a y ↦ v (f x) a (f y)).

Definition indiscrete_space_functor : Functor set_category topological_spaces.
Proof.
  refine '(@Functor.literal set_category topological_spaces
    {| map0 := (λ X ↦ indiscrete_space _ (carrier_is_set X));
       map1 := (λ X Y f ↦ morphism f (@continuous_into_indiscrete (indiscrete_space _ (carrier_is_set X)) Y f));
       preserves_identity := _;
       preserves_composition := _ |}).
  - intro X. apply continuous_map_eq. exact (refl _).
  - intros X Y Z g f. apply continuous_map_eq. exact (refl _).
Defined.

(** @math [7.2.120] Indiscrete is right adjoint. Every map into an indiscrete space is continuous. *)
Definition indiscrete_space_adjunction : Adjunction underlying_set_functor indiscrete_space_functor.
Proof.
  refine '(@Adjunction.literal _ _ underlying_set_functor indiscrete_space_functor
    {| transpose := _;
       natural_in_source := _;
       natural_in_target := _ |}).
  - intros X Y. equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := λ f ↦ morphism f (@continuous_into_indiscrete X Y f);
      inverse := underlying |}.
    + intro f. exact (refl _).
    + intro f. apply continuous_map_eq. exact (refl _).
  - intros W X Y f g. apply continuous_map_eq. exact (refl _).
  - intros X Y Z g h. apply continuous_map_eq. exact (refl _).
Defined.

(** In both directions retain the two maps. Functorial equality of
    morphisms is obtained from pointwise inverse laws by extensionality. *)
Section IsomorphismsOfSpaces.
  Context {X Y : TopologicalSpace}.
  Local Notation T := (topology X).
  Local Notation S := (topology Y).

  Definition homeomorphism_isomorphism (h : Homeomorphism T S) :
    Isomorphism topological_spaces X Y.
  Proof.
    pose (e := homeo_equiv h).
    refine '(@Isomorphism.literal topological_spaces X Y {|
      map := morphism e (homeo_continuous h);
      inverse := morphism (Equiv.inverse e) (homeo_inverse_continuous h);
      left_inverse := _; right_inverse := _ |}).
    - apply continuous_map_eq. exact (funext_equiv _ _ (Equiv.unit e))⁻¹%_eq.
    - apply continuous_map_eq. exact (funext_equiv _ _ (Equiv.counit e)).
  Defined.

  Definition isomorphism_homeomorphism (i : Isomorphism topological_spaces X Y) :
    Homeomorphism T S.
  Proof.
    pose (f := Isomorphism.map i). pose (g := Isomorphism.inverse i).
    pose (e := quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {|
      map := underlying f; inverse := underlying g;
      unit := happly ((ap underlying (Isomorphism.left_inverse i))⁻¹%_eq);
      counit := happly (ap underlying (Isomorphism.right_inverse i)) |}).
    exact (Homeomorphism.literal {| homeo_equiv := e;
      homeo_continuous := proof_of_continuity f;
      homeo_inverse_continuous := proof_of_continuity g |}).
  Defined.
End IsomorphismsOfSpaces.
