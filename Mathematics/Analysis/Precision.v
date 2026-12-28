(** * Positive rational precision

    Fix the comparison of the concrete rational line once. A separate
    instance in each field of a cut would repeat hundreds of auxiliary
    universe arguments through the generated field predicates. *)
From HoTTM.Mathematics Require Export Arithmetic.Archimedean Subsets.
Module Precision.
  Local Open Scope rational_scope.
  Local Opaque Rational.add Rational.neg Rational.mul.
  Import RationalInterval.
  Definition Precision := ∑ e : ℚ, RationalOrder.positive e.
  Definition unit : Precision := (Rational.one,
    RationalOrder.intro (Fractions.integral 1%Z) One.pt).
  Definition between (x y : ℚ) (p : x < y) : Precision :=
    (@Sig.pair ℚ (λ t ↦ HProp.carrier (RationalOrder.positive t)) (gap x y) p).
  Definition smaller (e : Precision) := half e.1.
  Definition advance (x : ℚ) (e : Precision) : x < x + e.1 :=
    extend x _ e.2.
  Definition shift_weak (t x y : ℚ) (h : x ≤ y) : x + t ≤ y + t.
  Proof.
    destruct (RationalOrder.compare x y) as [p|[p|p]].
    - rewrite p. exact (reflexive _).
    - exact (weak (shift t p)).
    - exact (disprove (h p)).
  Defined.
  Definition shift_reflect (t x y : ℚ) (h : x + t < y + t) : x < y.
  Proof.
    destruct (decide_lt x y) as [p|p].
    - exact p.
    - exact (disprove (shift_weak t y x p h)).
  Defined.
End Precision.

(** Keep points, tolerances and their comparison laws at one instance.
    This avoids independent copies of the rational quotient's universes in
    the generated predicates of every cut and regular approximation. *)
Prod Inductive Scale :=
  ring : CommutativeRing;
  cone : PositiveCone ring;
  linear : LinearOrderStructure cone;
  field : FieldStructure ring;
  precision : Type;
  unit : precision;
  shift : ring → precision → ring;
  retreat : ring → precision → ring;
  restore : ∏ x e, shift (retreat x e) e = x;
  shift_lt : ∏ e x y, Order.lt cone x y → Order.lt cone (shift x e) (shift y e);
  between : ∏ x y, Order.lt cone x y → precision;
  gap_shift : ∏ a b p x, shift x (between a b p) = CommutativeRing.add ring x (@Order.difference ring b a);
  close : ∏ x y p, shift x (between x y p) = y;
  advance : ∏ x e, Order.lt cone x (shift x e);
  reflect : ∏ e x y, Order.lt cone (shift x e) (shift y e) → Order.lt cone x y.

Prod Inductive IntervalAlgorithms (R : CommutativeRing) (P : PositiveCone R) :=
  decide_lt : ∏ x y, Sum (Order.lt P x y) (Order.lt P x y → Zero);
  below : R → R;
  above : R → R;
  below_lt : ∏ x, Order.lt P (below x) x;
  lt_above : ∏ x, Order.lt P x (above x);
  midpoint : R → R → R;
  midpoint_left : ∏ x y, Order.lt P x y → Order.lt P x (midpoint x y);
  midpoint_right : ∏ x y, Order.lt P x y → Order.lt P (midpoint x y) y.

Module RationalScale.
  Local Open Scope rational_scope.
  Import RationalInterval.
  Monomorphic Definition line : Scale :=
    Scale.literal {| ring := Rational.ring; cone := RationalOrder.cone; linear := RationalOrder.linear;
      field := Rational.field; precision := Precision.Precision; unit := Precision.unit;
      shift := λ x e ↦ x + e.1; retreat := λ x e ↦ gap e.1 x;
      restore := λ x e ↦ (Rational.add_comm (gap e.1 x) e.1 · close e.1 x)%_eq;
      shift_lt := λ e x y h ↦ RationalInterval.shift e.1 h;
      gap_shift := λ a b p x ↦ refl _;
      between := Precision.between; close := λ x y _ ↦ close x y;
      advance := Precision.advance; reflect := λ e ↦ Precision.shift_reflect e.1 |}.
  Definition ring := Scale.ring line.
  Definition cone := Scale.cone line.
  Definition linear := Scale.linear line.
  Definition field := Scale.field line.
  Definition Q := CommutativeRing.carrier ring.
  Definition E := Scale.precision line.
  Definition lt := Order.lt cone.
  Definition le (x y : Q) := negation_prop (lt y x).
  Definition shift := Scale.shift line.
  Definition retreat := Scale.retreat line.
  Definition restore := Scale.restore line.
  Definition shift_lt := Scale.shift_lt line.
  Definition gap_shift := Scale.gap_shift line.
  Definition unit := Scale.unit line.
  Definition between := Scale.between line.
  Definition close := Scale.close line.
  Definition advance := Scale.advance line.
  Definition shift_reflect := Scale.reflect line.
  Definition reflexive := Order.irreflexive cone.
  Definition trans := @Order.transitive ring cone.
  Arguments trans {x y z} _ _.
  Definition mixed := @Order.mixed ring cone linear.
  Arguments mixed {x y z} _ _.
  Definition mixed_right := @Order.mixed_right ring cone linear.
  Arguments mixed_right {x y z} _ _.
  Definition antisym := @Order.antisymmetric ring cone linear.
  Arguments antisym {x y} _ _.

  (** The algorithms on rationals are independent of the shift laws.
      Specialize them once to the same carrier. *)
  Monomorphic Definition intervals :=
    @IntervalAlgorithms.literal ring cone {|
      decide_lt := decide_lt; below := below; above := above; below_lt := below_lt;
      lt_above := lt_above; midpoint := midpoint;
      midpoint_left := midpoint_left; midpoint_right := midpoint_right |}.
  Definition decide_lt := IntervalAlgorithms.decide_lt intervals.
  Definition below := IntervalAlgorithms.below intervals.
  Definition above := IntervalAlgorithms.above intervals.
  Definition below_lt := IntervalAlgorithms.below_lt intervals.
  Definition lt_above := IntervalAlgorithms.lt_above intervals.
  Definition midpoint := IntervalAlgorithms.midpoint intervals.
  Definition midpoint_left := IntervalAlgorithms.midpoint_left intervals.
  Definition midpoint_right := IntervalAlgorithms.midpoint_right intervals.
  Declare Scope enclosure_scope.
  Infix "<" := lt : enclosure_scope.
  Infix "≤" := le : enclosure_scope.
End RationalScale.
