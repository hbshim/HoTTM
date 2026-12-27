(** The executable client has no dependency on formal differences. *)
From HoTTM.Mathematics.Arithmetic Require Import Division.
Import Division.
Local Open Scope nat_scope.
Local Open Scope integer_scope.

Fail Check HoTTM.FundamentalTheoremOfArithmetic.integer_domain.

Compute divmod (-17) 5 (signed_nonzero _).
Compute divmod (-17) (-5) (signed_nonzero _).
Compute divmod 17 (-5) (signed_nonzero _).
Compute divmod 17 5 (signed_nonzero _).
Compute (divmod (-0x11) 5 (signed_nonzero _)).1.

Example neg_pos : divmod (-17) 5 (signed_nonzero _) = (-4, 3%nat) := refl _.
Example neg_neg : divmod (-17) (-5) (signed_nonzero _) = (4, 3%nat) := refl _.
Example pos_neg : divmod 17 (-5) (signed_nonzero _) = (-3, 2%nat) := refl _.
Example pos_pos : divmod 17 5 (signed_nonzero _) = (3, 2%nat) := refl _.
Example negative_equation : -17 = 5 * (-4) + 3 := refl _.
Example two_negatives : -17 = (-5) * 4 + 3 := refl _.
Example exact_negative : divmod (-15) 5 (signed_nonzero _) = (-3, 0%nat) := refl _.
Example exact_both : divmod (-15) (-5) (signed_nonzero _) = (3, 0%nat) := refl _.
Example exact_positive : divmod 15 (-5) (signed_nonzero _) = (-3, 0%nat) := refl _.
Example zero_dividend : divmod 0 5 (signed_nonzero _) = (0, 0%nat) := refl _.
Example negative_zero : divmod (-0) (-5) (signed_nonzero _) = (0, 0%nat) := refl _.
Example unit_divisor : divmod (-17) (-1) (signed_nonzero _) = (17, 0%nat) := refl _.
Example small_negative : divmod (-1) 5 (signed_nonzero _) = (-1, 4%nat) := refl _.
Example print_read :
  let q := (divmod (-0x11) 5 (signed_nonzero _)).1 in
  Integer.Numerals.read (Integer.Numerals.write q) = (-4) := refl _.

Fail Check (divmod 17 0 (signed_nonzero _)).
Example zero_excluded (nz : 0%Z = 0%Z → Zero) : Zero := nz (refl _).

(** The proofs use the comparison with formal differences. *)
From HoTTM.Mathematics.Arithmetic Require Import EuclideanDomain Bezout.
Import FundamentalTheoremOfArithmetic.
Local Open Scope nat_scope.
Local Open Scope integer_scope.

Example quotient_equation (a b : ℤ) (nz : b = 0 → Zero) :
  let v := divmod a b nz in a = b * v.1 + v.2 := (Euclidean.divmod_valid a b nz).1.
Example remainder_range (a b : ℤ) (nz : b = 0 → Zero) :
  let r := (divmod a b nz).2 in (0 ≤ r)%nat × (r < Integer.magnitude b)%nat :=
  Euclidean.remainder_bounds a b nz.
Example agrees_on_naturals (n d : ℕ) :
  divmod n (Nat.succ d) (signed_nonzero _) =
    (Integer.of_nat (natural_division n d).1, (natural_division n d).2.1) :=
  Euclidean.natural_agreement n d.

(** Even with variable inputs the domain uses the given operations and
    both projections of its division data compute without a transport. *)
Example comparison_map (a : ℤ) : Comparison.equivalence a = Comparison.value a := refl _.
Example comparison_inverse (z : FundamentalTheoremOfArithmetic.Integer) :
  Equiv.inverse Comparison.equivalence z = Comparison.normalize z := refl _.
Example multiplication (a b : ℤ) : CommutativeRing.mul SignedRing.ring a b = a * b := refl _.
Example measure (a : ℤ) :
  EuclideanDomainStructure.measure integer_euclidean_domain a = Integer.magnitude a := refl _.
Example nondecrease (a b : ℤ) (nz : b = 0 → Zero) :
  (Integer.magnitude a ≤ Integer.magnitude (a * b))%nat :=
  EuclideanDomainStructure.nondecrease integer_euclidean_domain a b nz.
Example division_data (a b : ℤ) (nz : b = 0 → Zero) :
  let w := EuclideanDomainStructure.division integer_euclidean_domain a b nz in
  ((w.1, w.2.1) : ℤ × ℤ) = ((divmod a b nz).1, Integer.of_nat (divmod a b nz).2) := refl _.

Example bezout_identity (a b : ℤ) :
  let w := SignedBezout.bezout a b in
  BezoutGCD.gcd w = a * BezoutGCD.left_coefficient w + b * BezoutGCD.right_coefficient w :=
  BezoutGCD.identity (SignedBezout.bezout a b).
Example greatest_common_divisor (a b c : ℤ)
  (h : divides SignedRing.ring c a) (k : divides SignedRing.ring c b) :
  divides SignedRing.ring c (BezoutGCD.gcd (SignedBezout.bezout a b)) :=
  SignedBezout.greatest a b c h k.

(** The old extended algorithm also reduces on this signed input. *)
Definition certificate := SignedBezout.bezout (-7) 3.
Example gcd_value : BezoutGCD.gcd certificate = 1 := refl _.
Example left_coefficient : BezoutGCD.left_coefficient certificate = -1 := refl _.
Example right_coefficient : BezoutGCD.right_coefficient certificate = -2 := refl _.
Example linear_combination : 1 = (-7) * (-1) + 3 * (-2) := BezoutGCD.identity certificate.
