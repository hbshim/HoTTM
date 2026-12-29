(** * Adjunctions and universal arrows
    Mac Lane III.1 and IV.1–2. HoTT Book §9.3. *)
From HoTTM Require Export Foundation.

(** A universal arrow u from x to G represents maps x → Gd by composition
    with u. Contractibility of each factorization includes its equation. *)
Definition is_universal_arrow {C D : Category} (G : Functor D C) {x : C} {r : D}
  (u : QuiverH.Hom C x (QuiverMorphism.map0 G r)) :=
  ∏ d : D, is_equiv (λ f : QuiverH.Hom D r d ↦ Category.compose C (QuiverMorphism.map1 G f) u).

Definition universal_factorization {C D : Category} (G : Functor D C) {x : C} {r : D}
  (u : QuiverH.Hom C x (QuiverMorphism.map0 G r)) (h : is_universal_arrow G u)
  (d : D) (v : QuiverH.Hom C x (QuiverMorphism.map0 G d)) :
  is_contractible (∑ f : QuiverH.Hom D r d, Category.compose C (QuiverMorphism.map1 G f) u = v) :=
  contractible_fiber (equiv_sigma_isequiv _ _ (_, h d)) v.

(** @math [2.5.10] Transpose across a natural equivalence of hom-sets. *)
Prod Inductive Adjunction {C D : Category} (F : Functor C D) (G : Functor D C) :=
  transpose : ∏ (x : C) (y : D), QuiverH.Hom D (QuiverMorphism.map0 F x) y ≃ QuiverH.Hom C x (QuiverMorphism.map0 G y);
  natural_in_source {w x : C} {y : D} (f : QuiverH.Hom C w x) (g : QuiverH.Hom D (QuiverMorphism.map0 F x) y) :
    transpose w y (Category.compose D g (QuiverMorphism.map1 F f)) = Category.compose C (transpose x y g) f;
  natural_in_target {x : C} {y z : D} (g : QuiverH.Hom D (QuiverMorphism.map0 F x) y) (h : QuiverH.Hom D y z) :
    transpose x z (Category.compose D h g) = Category.compose C (QuiverMorphism.map1 G h) (transpose x y g).

Section UnitAndCounit.
  Context {C D : Category} {F : Functor C D} {G : Functor D C} (a : Adjunction F G).
  Local Notation T := (Adjunction.transpose a).

  Definition adjunction_unit_component (x : C) := T x _ (Category.identity D (QuiverMorphism.map0 F x)).
  Definition adjunction_counit_component (y : D) := Equiv.inverse (T _ y) (Category.identity C (QuiverMorphism.map0 G y)).

  Theorem transpose_by_unit {x : C} {y : D} (h : QuiverH.Hom D (QuiverMorphism.map0 F x) y) :
    T x y h = Category.compose C (QuiverMorphism.map1 G h) (adjunction_unit_component x).
  Proof.
    exact ((ap (T x y) (Category.right_unit D h))⁻¹ · Adjunction.natural_in_target a _ h)%_eq.
  Defined.

  Theorem inverse_transpose_by_counit {x : C} {y : D} (f : QuiverH.Hom C x (QuiverMorphism.map0 G y)) :
    Equiv.inverse (T x y) f = Category.compose D (adjunction_counit_component y) (QuiverMorphism.map1 F f).
  Proof.
    apply (equiv_injective (T x y)).
    exact (Equiv.counit (T x y) f · (Category.left_unit C f)⁻¹ ·
      (ap (λ k ↦ Category.compose C k f) (Equiv.counit (T _ y) _))⁻¹ ·
      (Adjunction.natural_in_source a f (adjunction_counit_component y))⁻¹)%_eq.
  Defined.

  Definition adjunction_unit : NaturalTransformation (Functoriality.identity C) (Functoriality.compose G F).
  Proof.
    refine '(@NaturalTransformation.literal C C (Functoriality.identity C) (Functoriality.compose G F)
      {| component := adjunction_unit_component;
         naturality := _ |}).
    intros x y f. exact ((transpose_by_unit (QuiverMorphism.map1 F f))⁻¹ ·
      (ap (T x _) (Category.left_unit D (QuiverMorphism.map1 F f)))⁻¹ ·
      Adjunction.natural_in_source a f (Category.identity D _))%_eq.
  Defined.

  Definition adjunction_counit : NaturalTransformation (Functoriality.compose F G) (Functoriality.identity D).
  Proof.
    refine '(@NaturalTransformation.literal D D (Functoriality.compose F G) (Functoriality.identity D)
      {| component := adjunction_counit_component;
         naturality := _ |}).
    intros y z h. apply (equiv_injective (T (QuiverMorphism.map0 G y) z)).
    exact (Adjunction.natural_in_target a (adjunction_counit_component y) h ·
      ap (Category.compose C (QuiverMorphism.map1 G h)) (Equiv.counit (T _ y) _) · Category.right_unit C _ ·
      (Category.left_unit C _)⁻¹ · (ap (λ k ↦ Category.compose C k (QuiverMorphism.map1 G h)) (Equiv.counit (T _ z) _))⁻¹ ·
      (Adjunction.natural_in_source a (QuiverMorphism.map1 G h) (adjunction_counit_component z))⁻¹)%_eq.
  Defined.

  Theorem left_triangle (x : C) :
    Category.compose D (adjunction_counit_component (QuiverMorphism.map0 F x)) (QuiverMorphism.map1 F (adjunction_unit_component x))
    = Category.identity D (QuiverMorphism.map0 F x).
  Proof.
    exact ((inverse_transpose_by_counit (adjunction_unit_component x))⁻¹ · (Equiv.unit (T x _) _)⁻¹)%_eq.
  Defined.

  Theorem right_triangle (y : D) :
    Category.compose C (QuiverMorphism.map1 G (adjunction_counit_component y)) (adjunction_unit_component (QuiverMorphism.map0 G y))
    = Category.identity C (QuiverMorphism.map0 G y).
  Proof.
    exact ((transpose_by_unit (adjunction_counit_component y))⁻¹ · Equiv.counit (T _ y) _)%_eq.
  Defined.

  (** @math [2.5.20] The unit component gives a universal arrow. *)
  Theorem unit_is_universal (x : C) : is_universal_arrow G (adjunction_unit_component x).
  Proof.
    intro y. apply (quasi_inverse_to_half_adjoint _).
    refine '{| QuasiInverse.inverse := Equiv.inverse (T x y) |}.
    - intro h. exact (Equiv.unit (T x y) h · ap (Equiv.inverse (T x y)) (transpose_by_unit h))%_eq.
    - intro f. exact ((transpose_by_unit (Equiv.inverse (T x y) f))⁻¹ · Equiv.counit (T x y) f)%_eq.
  Defined.
End UnitAndCounit.
