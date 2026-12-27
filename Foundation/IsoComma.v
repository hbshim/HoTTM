From HoTTM.Foundation Require Export CubePasting.
Local Open Scope eq_scope.

Module IsoComma.
Section Diagram.
  Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G).
  Local Notation V := QuiverMorphism.map0.
  Local Notation M := QuiverMorphism.map1.
  Local Notation Hom := QuiverH.Hom.

  Definition object := ∑ h : H, ∑ e : E, Hom G (V U h) (V F e).
  Definition hom (x y : object) :=
    ∑ v : Hom H x.1 y.1, ∑ q : Hom E x.2.1 y.2.1,
      Cell.square G x.2.2 (M U v) (M F q) y.2.2.
  Definition quiver : QuiverH := QuiverH.literal {| Obj := object; Hom := hom |}.

  Definition identity (x : object) : hom x x :=
    (Category.identity H x.1,(Category.identity E x.2.1,
       Cell.reedge (refl _) (Functor.preserves_identity U _)⁻¹ (Functor.preserves_identity F _)⁻¹ (refl _)
         (Cell.vertical_id G x.2.2))).

  Definition compose {x y z : object} (b : hom y z) (a : hom x y) : hom x z :=
    (Category.compose H b.1 a.1,(Category.compose E b.2.1 a.2.1,
       Cell.reedge (refl _) (Functor.preserves_composition U b.1 a.1)⁻¹
         (Functor.preserves_composition F b.2.1 a.2.1)⁻¹ (refl _) (Cell.vertical G a.2.2 b.2.2))).

  Definition inverse {x y : object} (a : hom x y) : hom y x :=
    (Groupoid.inverse H a.1,(Groupoid.inverse E a.2.1,
       Cell.reedge (refl _) (functor_preserves_inverses U _)⁻¹ (functor_preserves_inverses F _)⁻¹ (refl _)
         (Cell.reflect_vertical a.2.2))).

  Definition to_left : QuiverMorphism quiver H :=
    @QuiverMorphism.Build_QuiverMorphism quiver H (λ x ↦ x.1) (λ _ _ a ↦ a.1).
  Definition to_right : QuiverMorphism quiver E :=
    @QuiverMorphism.Build_QuiverMorphism quiver E (λ x ↦ x.2.1) (λ _ _ a ↦ a.2.1).

  (** A comparison of arrows consists of equalities of their two components
      and a comparison of the two square witnesses over these equalities. *)
  Definition hom_eq {x y : object} (m n : hom x y) (v : m.1 = n.1) (q : m.2.1 = n.2.1)
    (c : Cell.reedge (refl _) (ap (M U) v) (ap (M F) q) (refl _) m.2.2 = n.2.2) : m = n.
  Proof.
    destruct m as [a [b s]]. destruct n as [a' [b' t]]. cbn in v,q,c.
    destruct v. destruct q. cbn in c. destruct c. exact (refl _).
  Defined.

  Definition compatible {x y : object} (m n : hom x y) (v : m.1 = n.1) (q : m.2.1 = n.2.1) :=
    Cell.reedge (refl _) (ap (M U) v) (ap (M F) q) (refl _) m.2.2 = n.2.2.

End Diagram.

  (** These are precisely the higher comparisons left after the component
      unitors, associators and inverses have been fixed in H and E. *)
  Prod Inductive UnitAndAssociativityLaws {E H G : Groupoid} (F : Functor E G) (U : Functor H G) :=
    left_unit : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U (identity F U y) f) f (Category.left_unit H _) (Category.left_unit E _);
    right_unit : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U f (identity F U x)) f (Category.right_unit H _) (Category.right_unit E _);
    assoc : ∏ (a b c d : object F U) (h : hom F U c d) (g : hom F U b c) (f : hom F U a b),
      compatible F U (compose F U (compose F U h g) f) (compose F U h (compose F U g f)) (Category.assoc H _ _ _) (Category.assoc E _ _ _).

  Prod Inductive InverseLaws {E H G : Groupoid} (F : Functor E G) (U : Functor H G) :=
    left_inverse : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U (inverse F U f) f) (identity F U x) (Groupoid.left_inverse H _) (Groupoid.left_inverse E _);
    right_inverse : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U f (inverse F U f)) (identity F U y) (Groupoid.right_inverse H _) (Groupoid.right_inverse E _).

Section Laws.
  Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G).
  Definition category_from_cells (laws : UnitAndAssociativityLaws F U) : Category :=
    @Category.Build_Category (object F U) (hom F U) (identity F U) (@compose E H G F U)
      (λ x y f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.left_unit laws x y f))
      (λ x y f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.right_unit laws x y f))
      (λ a b c d h g f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.assoc laws a b c d h g f)).

  Definition groupoid_from_cells (laws : UnitAndAssociativityLaws F U) (inv : InverseLaws F U) : Groupoid :=
    @Groupoid.Build_Groupoid
    (Category.Obj (category_from_cells laws))
    (Category.Hom (category_from_cells laws))
    (Category.identity (category_from_cells laws))
    (@Category.compose (category_from_cells laws))
    (@Category.left_unit (category_from_cells laws))
    (@Category.right_unit (category_from_cells laws))
    (@Category.assoc (category_from_cells laws)) (@inverse E H G F U)
      (λ x y f ↦ hom_eq F U _ _ _ _ (InverseLaws.left_inverse inv x y f))
      (λ x y f ↦ hom_eq F U _ _ _ _ (InverseLaws.right_inverse inv x y f)).

  (** Set-valued target homs supply every comparison. *)
  Section OrdinaryTarget.
    Context (locally_set : ∏ (a b : G) (f g : QuiverH.Hom G a b) (p q : f = g), p = q).
    Definition ordinary_cells : UnitAndAssociativityLaws F U :=
      UnitAndAssociativityLaws.literal {| left_unit := λ _ _ _ ↦ locally_set _ _ _ _ _ _;
         right_unit := λ _ _ _ ↦ locally_set _ _ _ _ _ _;
         assoc := λ _ _ _ _ _ _ _ ↦ locally_set _ _ _ _ _ _ |}.
    Definition category : Category := category_from_cells ordinary_cells.
    Definition groupoid : Groupoid := groupoid_from_cells ordinary_cells
      InverseLaws.literal {| left_inverse := λ _ _ _ ↦ locally_set _ _ _ _ _ _;
         right_inverse := λ _ _ _ ↦ locally_set _ _ _ _ _ _ |}.
  End OrdinaryTarget.
End Laws.
End IsoComma.

(** Maps to the total space of a binary relation correspond to a pair
    of maps and a pointwise witness. Pullback cones are the equality case. *)
Definition maps_to_total_relation {T A B : Type} (R : Relation A B) :
  (T → ∑ a : A, ∑ b : B, R a b) ≃ (∑ g : T → A, ∑ h : T → B, ∏ t, R (g t) (h t)).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ m : T → ∑ a : A, ∑ b : B, R a b ↦ (λ t ↦ (m t).1,(λ t ↦ (m t).2.1,λ t ↦ (m t).2.2)))
    (λ c : ∑ g : T → A, ∑ h : T → B, ∏ t, R (g t) (h t) ↦ λ t ↦ (c.1 t,(c.2.1 t,c.2.2 t))) _ _).
  - intro m. apply (funext_equiv _ _). intro t.
    change (m t = ((m t).1,((m t).2.1,(m t).2.2))).
    generalize (m t). intros [a [b r]]. exact (refl _).
  - intros [g [h r]]. exact (refl _).
Defined.

Definition pullback_universal {T X Y Z : Type} (f : X → Z) (u : Y → Z) :
  (T → Pullback.object f u) ≃ @Pullback.cone T X Y Z f u :=
  maps_to_total_relation (λ y x ↦ u y = f x).

Univalence Definition pullback_cones {T X Y Z : Type} (f : X → Z) (u : Y → Z) :
  (T → Pullback.object f u) = @Pullback.cone T X Y Z f u.
Proof. ua. exact (pullback_universal f u). Defined.

Module IsoCommaCone.
  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (K : QuiverH).
    Local Notation obj := QuiverMorphism.map0.
    Local Notation mor := QuiverMorphism.map1.

    Definition cone := ∑ h : QuiverMorphism K H, ∑ e : QuiverMorphism K E,
      ∑ θ : ∏ a : K, QuiverH.Hom G (obj U (obj h a)) (obj F (obj e a)),
        ∏ (a b : K) (k : QuiverH.Hom K a b),
          Cell.square G (θ a) (mor U (mor h k)) (mor F (mor e k)) (θ b).

    Definition assemble (c : cone) : QuiverMorphism K (IsoComma.quiver F U) :=
      @QuiverMorphism.Build_QuiverMorphism K (IsoComma.quiver F U)
        (λ x ↦ (obj c.1 x,(obj c.2.1 x,c.2.2.1 x)))
        (λ a b k ↦ (mor c.1 k,(mor c.2.1 k,c.2.2.2 a b k))).

    Definition evaluate (m : QuiverMorphism K (IsoComma.quiver F U)) : cone :=
      (QuiverMorphism.compose (IsoComma.to_left F U) m,
       (QuiverMorphism.compose (IsoComma.to_right F U) m,(λ a ↦ (obj m a).2.2,λ a b k ↦ (mor m k).2.2))).

    Definition universal : QuiverMorphism K (IsoComma.quiver F U) ≃ cone.
    Proof.
      equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ evaluate assemble _ _).
      - intros [o k]. revert k. revert o.
        refine '(equiv_rect (equiv_inverse (@maps_to_total_relation K H E
          (λ h e ↦ QuiverH.Hom G (obj U h) (obj F e)))) _ _).
        intros [h [e θ]] k.
        refine '(ap (λ m ↦ @QuiverMorphism.Build_QuiverMorphism K (IsoComma.quiver F U)
          (λ a ↦ (h a,(e a,θ a))) m) _).
        apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b.
        apply (funext_equiv _ _). intro z.
        change (k a b z = ((k a b z).1,((k a b z).2.1,(k a b z).2.2))).
        generalize (k a b z). intros [v [q η]]. exact (refl _).
      - intros [[h hm] [[e em] [θ n]]]. exact (refl _).
    Defined.
  End Cones.
End IsoCommaCone.

Definition fiber_as_sum {X Y : Type} (f : X → Y) (a : Y) :
  Fiber.Fiber f a ≃ (∑ x, f x = a).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ v ↦ (Fiber.point v,Fiber.eq v)) (λ s ↦ @Fiber.Build_Fiber _ _ f a s.1 s.2) _ _).
  - intros [x p]. exact (refl _).
  - intros [x p]. exact (refl _).
Defined.

Definition fiber_square_at_reflexivity {E A : Type} (f : E → A) {x y : E} (p : f x = f y) :
  FiberSquare.condition f p (@Fiber.Build_Fiber E A f _ x (refl _)) (@Fiber.Build_Fiber E A f _ y (refl _))
  ≃ @lifted_equality E A f x y p :=
  equiv_compose (sigma_fiber_equiv (λ q ↦ eq_translation_equiv (Eq.counit (ap f q))⁻¹ (Eq.unit p)))
    (equiv_inverse (fiber_as_sum (ap f) p)).

Module IsoCommaFunctor.
  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (laws : IsoComma.UnitAndAssociativityLaws.UnitAndAssociativityLaws F U).
    Local Notation L := (@IsoComma.category_from_cells E H G F U laws).
    Definition left : Functor L H :=
      @Functor.Build_Functor L H (QuiverMorphism.map0 (IsoComma.to_left F U))
        (λ _ _ f ↦ QuiverMorphism.map1 (IsoComma.to_left F U) f)
        (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).
    Definition right : Functor L E :=
      @Functor.Build_Functor L E (QuiverMorphism.map0 (IsoComma.to_right F U))
        (λ _ _ f ↦ QuiverMorphism.map1 (IsoComma.to_right F U) f)
        (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).
    Definition comparison : NaturalTransformation (Functoriality.compose U left) (Functoriality.compose F right) :=
      @NaturalTransformation.Build_NaturalTransformation _ _ (Functoriality.compose U left) (Functoriality.compose F right)
        (λ x ↦ x.2.2) (λ x y m ↦ m.2.2).

    (** Preservation of identity and composition concerns arrows of the
        iso-comma category, including their naturality squares. *)
    Definition cone (K : Category) := ∑ c : IsoCommaCone.cone F U K,
      @functor_laws K L (IsoCommaCone.assemble F U K c).
    Definition universal (K : Category) : Functor K L ≃ cone K :=
      equiv_compose (functor_data K L)
        (equiv_inverse (reindex_total (equiv_inverse (IsoCommaCone.universal F U K)) (@functor_laws K L))).
  End Cones.
End IsoCommaFunctor.

Definition equality_pullback_hom {E H G : Type} (f : E → G) (u : H → G) (x y : Pullback.object f u) :
  (x = y) ≃ @IsoComma.hom (EqGrpd E) (EqGrpd H) (EqGrpd G)
             (equality_functor f) (equality_functor u) x y.
Proof.
  destruct x as [a [b s]]. destruct y as [c [d t]].
  refine '(equiv_compose (sigma_eq_equiv (a,(b,s)) (c,(d,t))) (sigma_fiber_equiv _)).
  intro v. cbn in v. revert b d s t. destruct v as [a]. intros b d s t.
  refine '(equiv_compose (sigma_eq_equiv (b,s) (d,t)) (sigma_fiber_equiv _)).
  intro q. cbn in q. revert s t. destruct q as [b]. intros s t.
  exact (eq_translation_equiv (Eq.counit s) (Eq.unit t)⁻¹).
Defined.

Definition equality_pullback_quiver {E H G : Type} (f : E → G) (u : H → G) :
  equality_quiver (Pullback.object f u) = @IsoComma.quiver (EqGrpd E) (EqGrpd H) (EqGrpd G)
       (equality_functor f) (equality_functor u).
Proof.
  refine '(ap (@QuiverH.Build_QuiverH (Pullback.object f u)) _).
  apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b.
  exact (ua (equality_pullback_hom f u a b)).
Defined.
