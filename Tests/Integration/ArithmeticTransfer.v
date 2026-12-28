(** Import the formal differences first. Their names and operations remain
    available alongside the signed ones, with no coercion between carriers. *)
From HoTTM.Mathematics.Arithmetic Require Import FormalBezout.
Local Open Scope nat_scope.
Definition legacy (n : ℕ) : Integer := of_nat (n + 1).

From HoTTM.Mathematics Require Import Arithmetic.
Example legacy_embedding (n : ℕ) : legacy n = difference (n + 1) 0 := refl _.
Example signed_embedding (n : ℕ) : (n : ℤ) = Integer.of_nat n := refl _.
Fail Definition to_formal (z : ℤ) : Integer := z.
Fail Definition to_signed (u : Integer) : ℤ := u.

Import Comparison Division.
Local Open Scope integer_scope.

Section CounterComputation.
  Context (q r t d : ℕ).
  Example counter_reset :
    step d (Counter.Build_Counter q r 0%nat) = Counter.Build_Counter (Nat.succ q) 0%nat d := refl _.
  Example counter_advance :
    step d (Counter.Build_Counter q r (Nat.succ t)) = Counter.Build_Counter q (Nat.succ r) t := refl _.
  Example counter_initial : count 0%nat d = Counter.Build_Counter 0%nat 0%nat d := refl _.
  Example counter_partial (e : d = t) :
    ap (λ u ↦ Counter.literal {| quotient := q; remainder := 0%nat; complement := u |}) e =
    ap (Counter.Build_Counter q 0%nat) e := refl _.
End CounterComputation.

Example forward_map (x : ℤ) : map graph x = value x := refl _.
Example backward_map (z : Integer) : map reverse z = normalize z := refl _.
Example addition (x y : ℤ) : CommutativeRing.add SignedRing.ring x y = x + y := refl _.
Example assoc (x y z : ℤ) : (x + y) + z = x + (y + z) :=
  CommutativeRing.add_assoc SignedRing.ring x y z.
Example distribute (x y z : ℤ) : x * (y + z) = x * y + x * z :=
  CommutativeRing.distrib SignedRing.ring x y z.
Example magnitude_product (a b : ℤ) :
  Integer.magnitude (a * b) = nat_mul (Integer.magnitude a) (Integer.magnitude b) :=
  SignedRing.magnitude_mul a b.

(** Check the source and transferred certificates at precisely the same type. *)
Definition earlier : ∏ u v : Integer, (v = of_nat 0 → Zero) → FormalDivision.result u v :=
  integer_division.
Definition transferred : ∏ u v : Integer, (v = of_nat 0 → Zero) →
    ∑ q : Integer, ∑ r : ℕ, (u = integer_add (integer_mul v q) (of_nat r)) × nat_lt r (absolute v) :=
  FormalDivision.division.

Definition nonzero (v : Integer) (nz : v = of_nat 0 → Zero) :
    map reverse v = Integer.zero → Zero :=
  λ e ↦ nz (comap (Param01_paths _ _ reverse v (map reverse v)
    (map_in_R reverse v (map reverse v) (refl _)) old_zero Integer.zero zero_graph) e).

Example computed_pair (u v : Integer) (nz : v = of_nat 0 → Zero) :
  let w := FormalDivision.division u v nz in
  let s := divmod (map reverse u) (map reverse v) (nonzero v nz) in
  ((w.1, w.2.1) : Integer × ℕ) = (value s.1, s.2).
Proof.
  lazy beta iota zeta delta - [divmod value normalize equivalence old_zero Integer Integer.of_nat Param01_paths].
  exact (refl _).
Defined.

Example old_equation (u v : Integer) (nz : v = of_nat 0 → Zero) :
  let w := FormalDivision.division u v nz in
  u = integer_add (integer_mul v w.1) (of_nat w.2.1) :=
  (FormalDivision.division u v nz).2.2.1.
Example old_bound (u v : Integer) (nz : v = of_nat 0 → Zero) :
  nat_lt (FormalDivision.division u v nz).2.1 (absolute v) :=
  (FormalDivision.division u v nz).2.2.2.

Example bezout_data (a b : ℤ) :
  let w := SignedBezout.bezout a b in
  let d := integer_bezout (value a) (value b) in
  ((BezoutGCD.gcd w, (BezoutGCD.left_coefficient w, BezoutGCD.right_coefficient w)) : ℤ × (ℤ × ℤ))
    = (normalize (BezoutGCD.gcd d),
       (normalize (BezoutGCD.left_coefficient d), normalize (BezoutGCD.right_coefficient d))).
Proof.
  lazy beta iota zeta delta - [normalize value integer_bezout Integer equivalence integer_ring SignedRing.ring].
  exact (refl _).
Defined.

(** Check the cofactor map on an arbitrary old witness, independently of
    the choice of gcd. The public certificates below use it on both sides. *)
Example cofactor (g : Integer) (a : ℤ) (h : divides integer_ring g (value a)) :
  (HoTTM.Mathematics.Arithmetic.Bezout.SignedBezout.common g a h).1 = map reverse h.1 :=
  refl _.

Definition realizes (c a : ℤ) (h : divides SignedRing.ring c a) : a = c * h.1 := h.2.
Example left_factor (a b : ℤ) :
  let w := SignedBezout.bezout a b in
  a = BezoutGCD.gcd w * (BezoutGCD.divides_left w).1 :=
  realizes _ _ (BezoutGCD.divides_left (SignedBezout.bezout a b)).
Example right_factor (a b : ℤ) :
  let w := SignedBezout.bezout a b in
  b = BezoutGCD.gcd w * (BezoutGCD.divides_right w).1 :=
  realizes _ _ (BezoutGCD.divides_right (SignedBezout.bezout a b)).

Example cancellation (a x y : ℤ) (h : a = 0 → Zero) (e : a * x = a * y) : x = y :=
  IntegralDomainStructure.cancel SignedRing.domain a h x y e.

Definition certificate := SignedBezout.bezout (-12) 18.
Example gcd_value : BezoutGCD.gcd certificate = 6 := refl _.
Example left_value : BezoutGCD.left_coefficient certificate = 1 := refl _.
Example right_value : BezoutGCD.right_coefficient certificate = 1 := refl _.
Example common_six : divides SignedRing.ring 6 (BezoutGCD.gcd certificate) :=
  SignedBezout.greatest (-12) 18 6 (-2,refl _) (3,refl _).

(** Neither representative is in signed normal form. *)
Definition positive (h : difference 8 3 = of_nat 0) : Zero :=
  @succ_ne_zero 4 (ap absolute h).
Definition negative_divisor (h : difference 2 7 = of_nat 0) : Zero :=
  @succ_ne_zero 4 (ap absolute h).
Definition out (a b : Integer) (h : b = of_nat 0 → Zero) : ℤ × ℕ :=
  let w := FormalDivision.division a b h in (normalize w.1, w.2.1).
Example mixed : out (difference 9 26) (difference 8 3) positive = (-4, 3%nat) := refl _.
Example exact_two_negatives :
  out (difference 8 23) (difference 2 7) negative_divisor = (3, 0%nat) := refl _.
