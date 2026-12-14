(** * The two adjoints of the underlying-set functor
    Mac Lane II.1, IV.2 and V.9. *)
From HoTTM.Mathematics.CategoryTheory Require Import Adjunctions FunctorCategories.
From HoTTM.Mathematics Require Import GeneralTopology TruncatedTypes SetsAndEmbeddings.

Definition continuous_maps (X Y : TopologicalSpace) :=
  ∑ f : TopologicalSpace.carrier X → TopologicalSpace.carrier Y, continuous (topology X) (topology Y) f.

Local Definition continuity_is_prop {X Y : TopologicalSpace} (f : TopologicalSpace.carrier X → TopologicalSpace.carrier Y) :
  is_prop (continuous (topology X) (topology Y) f) :=
  prop_valued_pi_is_prop (λ V ↦ prop_valued_pi_is_prop (λ v ↦ HProp.witness (is_open (topology X) (preimage f V)))).

Local Definition continuous_map_eq {X Y : TopologicalSpace} (f g : continuous_maps X Y) (p : f.1 = g.1) : f = g :=
  Equiv.inverse (subtype_eq_equiv (@continuity_is_prop X Y) f g) p.

Definition topological_spaces : Category.
Proof.
  refine '(@Category.Build_Category {| IndexedQuiver.obj := TopologicalSpace; IndexedQuiver.hom := continuous_maps |}
    (λ X ↦ (id _, continuous_id (topology X))) (λ X Y Z g f ↦ (g.1 ∘ f.1, continuous_compose f.2 g.2)) _ _ _).
  - intros X Y f. apply continuous_map_eq. exact (refl _).
  - intros X Y f. apply continuous_map_eq. exact (refl _).
  - intros W X Y Z h g f. apply continuous_map_eq. exact (refl _).
Defined.

Definition topological_spaces_have_hom_sets : has_hom_sets topological_spaces :=
  λ X Y ↦ sigma_is_set (forall_is_set (λ _ ↦ TopologicalSpace.carrier_set Y))
    (λ f ↦ prop_is_set (@continuity_is_prop X Y f)).

Definition underlying_set_functor : Functor topological_spaces set_category :=
  @Functor.Build_Functor _ _ (@QuiverMorphism.Build_QuiverMorphism topological_spaces set_category
    (λ X ↦ TruncatedType.Build_TruncatedType (trunc_index_S (trunc_index_S minus_two)) (TopologicalSpace.carrier X)
      (λ x y ↦ equality_is_contractible_of_prop (TopologicalSpace.carrier_set X x y)))
    (λ X Y f ↦ f.1)) (λ X ↦ refl _) (λ X Y Z g f ↦ refl _).

Local Definition carrier_is_set (X : set_category) : is_set (TruncatedType.carrier X) :=
  λ x y ↦ prop_of_eq_contr (TruncatedType.witness X x y).

Definition discrete_space_functor : Functor set_category topological_spaces.
Proof.
  refine '(@Functor.Build_Functor _ _ (@QuiverMorphism.Build_QuiverMorphism set_category topological_spaces
    (λ X ↦ discrete_space _ (carrier_is_set X)) (λ X Y f ↦ (f, λ V v ↦ One.pt))) _ _).
  - intro X. apply continuous_map_eq. exact (refl _).
  - intros X Y Z g f. apply continuous_map_eq. exact (refl _).
Defined.

Definition discrete_space_adjunction : Adjunction discrete_space_functor underlying_set_functor.
Proof.
  refine '(@Adjunction.Build_Adjunction _ _ discrete_space_functor underlying_set_functor _ _ _).
  - intros X Y. equiv_from_qinv. refine '{| QuasiInvertibleMap.map := Sig.pr1;
      QuasiInvertibleMap.inverse := λ f ↦ (f, λ V v ↦ One.pt) |}.
    + intro f. apply (@continuous_map_eq (QuiverMorphism.obj discrete_space_functor X) Y). exact (refl _).
    + intro f. exact (refl _).
  - intros W X Y f g. exact (refl _).
  - intros X Y Z g h. exact (refl _).
Defined.

Local Definition continuous_into_indiscrete (X : TopologicalSpace) {Y : set_category}
  (f : TopologicalSpace.carrier X → TruncatedType.carrier Y) : continuous (topology X) (indiscrete _) f :=
  λ V v ↦ indiscrete_coarsest (topology X) (preimage f V) (λ x a y ↦ v (f x) a (f y)).

Definition indiscrete_space_functor : Functor set_category topological_spaces.
Proof.
  refine '(@Functor.Build_Functor _ _ (@QuiverMorphism.Build_QuiverMorphism set_category topological_spaces
    (λ X ↦ indiscrete_space _ (carrier_is_set X))
    (λ X Y f ↦ (f, @continuous_into_indiscrete (indiscrete_space _ (carrier_is_set X)) Y f))) _ _).
  - intro X. apply continuous_map_eq. exact (refl _).
  - intros X Y Z g f. apply continuous_map_eq. exact (refl _).
Defined.

Definition indiscrete_space_adjunction : Adjunction underlying_set_functor indiscrete_space_functor.
Proof.
  refine '(@Adjunction.Build_Adjunction _ _ underlying_set_functor indiscrete_space_functor _ _ _).
  - intros X Y. equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ f ↦ (f, @continuous_into_indiscrete X Y f);
      QuasiInvertibleMap.inverse := Sig.pr1 |}.
    + intro f. exact (refl _).
    + intro f. apply (@continuous_map_eq X (QuiverMorphism.obj indiscrete_space_functor Y)). exact (refl _).
  - intros W X Y f g. apply (@continuous_map_eq W (QuiverMorphism.obj indiscrete_space_functor Y)). exact (refl _).
  - intros X Y Z g h. apply (@continuous_map_eq X (QuiverMorphism.obj indiscrete_space_functor Z)). exact (refl _).
Defined.
