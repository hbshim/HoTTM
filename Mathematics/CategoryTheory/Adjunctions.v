(** * Adjunctions and universal arrows
    Mac Lane III.1 and IV.1–2. HoTT Book §9.3. *)
From HoTTM Require Export Foundation.

(** A universal arrow u from x to G represents maps x → Gd by composition
    with u. Contractibility of each factorization includes its equation. *)
Definition is_universal_arrow {C D : Category} (G : Functor D C) {x : C} {r : D}
  (u : IndexedQuiver.hom C x (QuiverMorphism.obj G r)) :=
  ∏ d : D, is_equiv (λ f : IndexedQuiver.hom D r d ↦ Category.compose C (QuiverMorphism.hom G f) u).

Definition universal_factorization {C D : Category} (G : Functor D C) {x : C} {r : D}
  (u : IndexedQuiver.hom C x (QuiverMorphism.obj G r)) (h : is_universal_arrow G u)
  (d : D) (v : IndexedQuiver.hom C x (QuiverMorphism.obj G d)) :
  is_contractible (∑ f : IndexedQuiver.hom D r d, Category.compose C (QuiverMorphism.hom G f) u = v) :=
  contractible_fiber (equiv_sigma_isequiv _ _ (_, h d)) v.

Prod Inductive Adjunction {C D : Category} (F : Functor C D) (G : Functor D C) := {
  transpose : ∏ (x : C) (y : D), IndexedQuiver.hom D (QuiverMorphism.obj F x) y ≃ IndexedQuiver.hom C x (QuiverMorphism.obj G y);
  natural_in_source : ∏ (w x : C) (y : D) (f : IndexedQuiver.hom C w x) (g : IndexedQuiver.hom D (QuiverMorphism.obj F x) y),
    transpose w y (Category.compose D g (QuiverMorphism.hom F f)) = Category.compose C (transpose x y g) f;
  natural_in_target : ∏ (x : C) (y z : D) (g : IndexedQuiver.hom D (QuiverMorphism.obj F x) y) (h : IndexedQuiver.hom D y z),
    transpose x z (Category.compose D h g) = Category.compose C (QuiverMorphism.hom G h) (transpose x y g)
}.
Arguments Adjunction.transpose {C D F G} _ _ _.
Arguments Adjunction.natural_in_source {C D F G} _ {w x y} _ _.
Arguments Adjunction.natural_in_target {C D F G} _ {x y z} _ _.

Section UnitAndCounit.
  Context {C D : Category} {F : Functor C D} {G : Functor D C} (a : Adjunction F G).
  Local Notation T := (Adjunction.transpose a).

  Definition adjunction_unit_component (x : C) := T x _ (Category.identity D (QuiverMorphism.obj F x)).
  Definition adjunction_counit_component (y : D) := Equiv.inverse (T _ y) (Category.identity C (QuiverMorphism.obj G y)).

  Theorem transpose_by_unit {x : C} {y : D} (h : IndexedQuiver.hom D (QuiverMorphism.obj F x) y) :
    T x y h = Category.compose C (QuiverMorphism.hom G h) (adjunction_unit_component x).
  Proof.
    exact ((ap (T x y) (Category.right_unit D h))⁻¹ · Adjunction.natural_in_target a _ h)%_eq.
  Defined.

  Theorem inverse_transpose_by_counit {x : C} {y : D} (f : IndexedQuiver.hom C x (QuiverMorphism.obj G y)) :
    Equiv.inverse (T x y) f = Category.compose D (adjunction_counit_component y) (QuiverMorphism.hom F f).
  Proof.
    apply (equiv_injective (T x y)).
    exact (Equiv.counit (T x y) f · (Category.left_unit C f)⁻¹ ·
      (ap (λ k ↦ Category.compose C k f) (Equiv.counit (T _ y) _))⁻¹ ·
      (Adjunction.natural_in_source a f (adjunction_counit_component y))⁻¹)%_eq.
  Defined.

  Definition adjunction_unit : NaturalTransformation (Functoriality.identity C) (Functoriality.compose G F).
  Proof.
    refine '(@NaturalTransformation.Build_NaturalTransformation C C (Functoriality.identity C) (Functoriality.compose G F) adjunction_unit_component _).
    intros x y f. exact ((transpose_by_unit (QuiverMorphism.hom F f))⁻¹ ·
      (ap (T x _) (Category.left_unit D (QuiverMorphism.hom F f)))⁻¹ ·
      Adjunction.natural_in_source a f (Category.identity D _))%_eq.
  Defined.

  Definition adjunction_counit : NaturalTransformation (Functoriality.compose F G) (Functoriality.identity D).
  Proof.
    refine '(@NaturalTransformation.Build_NaturalTransformation D D (Functoriality.compose F G) (Functoriality.identity D) adjunction_counit_component _).
    intros y z h. apply (equiv_injective (T _ _)).
    exact (Adjunction.natural_in_target a (adjunction_counit_component y) h ·
      ap (Category.compose C (QuiverMorphism.hom G h)) (Equiv.counit (T _ y) _) · Category.right_unit C _ ·
      (Category.left_unit C _)⁻¹ · (ap (λ k ↦ Category.compose C k (QuiverMorphism.hom G h)) (Equiv.counit (T _ z) _))⁻¹ ·
      (Adjunction.natural_in_source a (QuiverMorphism.hom G h) (adjunction_counit_component z))⁻¹)%_eq.
  Defined.

  Theorem left_triangle (x : C) :
    Category.compose D (adjunction_counit_component (QuiverMorphism.obj F x)) (QuiverMorphism.hom F (adjunction_unit_component x))
    = Category.identity D (QuiverMorphism.obj F x).
  Proof.
    exact ((inverse_transpose_by_counit (adjunction_unit_component x))⁻¹ · (Equiv.unit (T x _) _)⁻¹)%_eq.
  Defined.

  Theorem right_triangle (y : D) :
    Category.compose C (QuiverMorphism.hom G (adjunction_counit_component y)) (adjunction_unit_component (QuiverMorphism.obj G y))
    = Category.identity C (QuiverMorphism.obj G y).
  Proof.
    exact ((transpose_by_unit (adjunction_counit_component y))⁻¹ · Equiv.counit (T _ y) _)%_eq.
  Defined.

  Theorem unit_is_universal (x : C) : is_universal_arrow G (adjunction_unit_component x).
  Proof.
    intro y. apply (quasi_inverse_to_half_adjoint _).
    refine '{| QuasiInverse.inverse := Equiv.inverse (T x y) |}.
    - intro h. exact (Equiv.unit (T x y) h · ap (Equiv.inverse (T x y)) (transpose_by_unit h))%_eq.
    - intro f. exact ((transpose_by_unit (Equiv.inverse (T x y) f))⁻¹ · Equiv.counit (T x y) f)%_eq.
  Defined.
End UnitAndCounit.
