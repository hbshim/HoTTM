(** * Rational intervals and positive precision *)
From HoTTM.Mathematics.Arithmetic Require Export RationalOrder.

Module RationalInterval.
  Import Rational RationalOrder.
  Local Open Scope rational_scope.
  Definition halves : (1 // 2) + (1 // 2) = one.
  Proof. apply (eq_fraction _ _).2. exact (refl _). Defined.
  Local Opaque Rational.add Rational.neg Rational.mul Rational.zero Rational.one.
  Definition reflexive (x : ℚ) : x ≤ x := Order.irreflexive cone x.
  Definition trans {x y z : ℚ} (p : x < y) (q : y < z) : x < z :=
    Order.transitive cone p q.
  Definition weak {x y : ℚ} (p : x < y) : x ≤ y := Order.weak cone p.
  Definition mixed {x y z : ℚ} (p : x ≤ y) (q : y < z) : x < z :=
    Order.mixed cone linear p q.
  Definition mixed_right {x y z : ℚ} (p : x < y) (q : y ≤ z) : x < z :=
    Order.mixed_right cone linear p q.
  Definition le_trans {x y z : ℚ} (p : x ≤ y) (q : y ≤ z) : x ≤ z :=
    Order.le_trans cone linear p q.
  Definition antisym {x y : ℚ} (p : x ≤ y) (q : y ≤ x) : x = y :=
    Order.antisymmetric cone linear p q.
  Definition translate (t : ℚ) {x y : ℚ} (p : x < y) : t + x < t + y :=
    Order.translate cone t _ _ p.
  Definition shift (t : ℚ) {x y : ℚ} (p : x < y) : x + t < y + t.
  Proof.
    rewrite (add_comm x t). rewrite (add_comm y t). exact (translate t p).
  Defined.
  Definition gap (x y : ℚ) := neg x + y.
  Definition close (x y : ℚ) : x + gap x y = y :=
    ((add_assoc x (neg x) y)⁻¹ · ap (λ t ↦ add t y) (add_neg x) · add_comm zero y · add_zero y)%_eq.
  Definition extend (x t : ℚ) (p : positive t) : x < x + t :=
    transport (λ u ↦ HProp.carrier (u < x + t)) (add_zero x)
      (translate x ((Order.lt_zero cone _).2 p)).
  Definition before (x t : ℚ) (p : positive t) : gap t x < x :=
    transport (λ u ↦ HProp.carrier (gap t x < u))
      (add_comm (gap t x) t · close t x)%_eq (extend _ _ p).
  Definition below (x : ℚ) := gap one x.
  Definition above (x : ℚ) := x + one.
  Definition below_lt (x : ℚ) : below x < x := before x one (PositiveCone.contains_one cone).
  Definition lt_above (x : ℚ) : x < above x := extend x one (PositiveCone.contains_one cone).
  Definition half (x : ℚ) := (1 // 2) * x.
  Definition half_positive (x : ℚ) (p : positive x) : positive (half x) :=
    product _ _ (RationalOrder.intro (Fraction.Build_Fraction 1%Z 2%Z One.pt) One.pt) p.
  Definition twice (x : ℚ) : half x + half x = x.
  Proof.
    exact ((Ring.distrib_right (underlying_ring ring) (1 // 2) (1 // 2) x)⁻¹ ·
      ap (λ t ↦ t * x) halves · Fields.left_one ring x)%_eq.
  Defined.
  Definition midpoint (x y : ℚ) := x + half (gap x y).
  Definition midpoint_left (x y : ℚ) (p : x < y) : x < midpoint x y :=
    extend x _ (half_positive _ p).
  Definition midpoint_right (x y : ℚ) (p : x < y) : midpoint x y < y.
  Proof.
    pose (t := half (gap x y)).
    exact (transport (λ z ↦ HProp.carrier (midpoint x y < z))
      (add_assoc x t t · ap (add x) (twice (gap x y)) · close x y)%_eq
      (extend (midpoint x y) t (half_positive _ p))).
  Defined.
  Definition decide_lt (x y : ℚ) : Sum (x < y) (y ≤ x).
  Proof.
    destruct (compare x y) as [e|[p|q]].
    - apply Sum.inr. rewrite e. exact (reflexive y).
    - exact (Sum.inl p).
    - exact (Sum.inr (weak q)).
  Defined.
End RationalInterval.
