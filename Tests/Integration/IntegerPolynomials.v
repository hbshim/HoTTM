(** A fresh client. The last open scope supplies the default arithmetic. *)
From HoTTM.Mathematics.Arithmetic Require Import Polynomials.
Local Open Scope nat_scope.
Local Open Scope integer_scope.
Local Open Scope polynomial_scope.

Definition f := (X + 2) * (X - 3).
Definition mixed (n : ℕ) (z : ℤ) (p : ℤ[X]) := p * (X + n) - z * X ^ n + n.

Example expanded : f = ⟦-6; -1; 1⟧ := refl _.
Example by_powers : f = X ^ 2 - X - 6 := refl _.
Example at_four : eval f 4 = 6%Z := refl _.
Example mixed_at_X : mixed 2 (-3) X = ⟦2; 2; 4⟧ := refl _.

Compute f.
Compute coeff f 0.
Compute coeff f 1.
Compute coeff f 2.
Compute eval f 4.
Compute (f - f).
Compute (1 - X ^ 3).
Compute (mixed 2 (-3) X).

(** Formal equality keeps internal zeros and discards only trailing zeros. *)
Example padding (a b : ℤ) : ⟦a; b; 0; 0⟧ = ⟦a; b⟧ := refl _.
Example gap : ⟦1; 0; -1; 0⟧ = 1 - X ^ 2 := refl _.
Example low : coeff f 0 = (-6)%Z := refl _.
Example middle : coeff f 1 = (-1)%Z := refl _.
Example high : coeff f 2 = 1%Z := refl _.
Example beyond : coeff f 3 = 0%Z := refl _.
Example leading_cancellation : f - X ^ 2 = ⟦-6; -1⟧ := refl _.
Example cancellation : f - f = 0 := refl _.
Fail Definition symbolic_reduction (p : ℤ[X]) : p - p = 0 := refl _.
Example symbolic_cancellation (p : ℤ[X]) : p - p = 0 := Polynomial.sub_self p.
Example zero_power (p : ℤ[X]) : p ^ 0 = 1 := refl _.

(** The exponent and coefficient index are natural even in polynomial scope.
    Select the smaller arithmetic explicitly inside a mixed expression. *)
Example exponent (n : ℕ) : X ^ (n + 1) = Polynomial.pow X (n + 1)%nat := refl _.
Fail Check (X ^ (-1)).
Example integer_sum (n : ℕ) (z : ℤ) : (n + z)%Z = Integer.add (Integer.of_nat n) z := refl _.
Example natural_sum (n : ℕ) : (n + 1)%nat = Nat.add n 1 := refl _.
Example variable_chain (n : ℕ) (z : ℤ) (p : ℤ[X]) :
  p + n - z = p + Polynomial.constant (Integer.of_nat n) - Polynomial.constant z := refl _.
Example grouped (n : ℕ) (z : ℤ) (p : ℤ[X]) :
  p + (n + z)%Z = p + (n + z)%poly :=
  ap (Polynomial.add p) (Polynomial.constant_add n z).

Set Printing Coercions.
Print mixed.
Unset Printing Coercions.

(** Signed decimal and hexadecimal literals, and the existing natural scopes. *)
Example negative : ((-2) ^ 3 + 5)%Z = (-3)%Z := refl _.
Example negative_product : ((-4) * (-3))%Z = 12%Z := refl _.
Example integer_cancellation : ((-17) + 17)%Z = 0%Z := refl _.
Example signed_hex : (-0xF)%Z = (-15)%Z := refl _.
Example integer_zero : (-0)%Z = 0%Z := refl _.
Example polynomial_zero : (-0x0)%poly = 0 := refl _.
Example constant : (-12)%poly = Polynomial.constant (-12)%Z := refl _.
Example typed_constant : (-12 : ℤ[X]) = ⟦-12; 0⟧ := refl _.
Example natural_hex : 31%nat = 0x1f%hexnat := refl _.
Example binary : 10%binNat = 0xA%binNat := refl _.
Fail Definition negative_natural : ℕ := (-1)%nat.

Compute ((-2) ^ 3 + 5)%Z.
Compute (-0xF)%Z.
Compute (-0)%Z.
Compute (-0x0)%poly.
Compute (0 * X - 12).
Compute (1 + 2)%nat.

Example signed_roundtrip :
  Integer.Numerals.read (Integer.Numerals.write (-15)) = (-15)%Z := refl _.
Example constant_roundtrip :
  Polynomial.Numerals.write (Polynomial.Numerals.read (-12)%int) = Some (-12)%int := refl _.
Example nonconstant_printer : Polynomial.Numerals.write f = None := refl _.
