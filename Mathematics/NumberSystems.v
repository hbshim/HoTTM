(** * The real, complex and quaternion number systems

    Import this file for the concrete tower. The core rational, cut,
    Cauchy and coordinate constructions can each be imported separately. *)
From HoTTM.Mathematics.Analysis Require Export Norms BisectionValue CauchyField Completeness RegularCompletion.
Local Notation R := RealRing.ring.
Notation "'ℝ'" := Dedekind.Real.Real : type_scope.
Notation "'ℂ'" := (Complex R) : type_scope.
Notation "'ℍ'" := (Quaternion R) : type_scope.

Module NumberLine.
  Definition of_rational : ℚ → ℝ := Dedekind.rational.
  Definition of_integer (z : ℤ) : ℝ := of_rational (Rational.of_integer z).
  Definition of_natural (n : ℕ) : ℝ := of_integer (Integer.of_nat n).
  Definition complex : ℝ → ℂ := ComplexNumbers.scalar R.
  Definition quaternion : ℂ → ℍ := Hamilton.of_complex R.
  Definition scalar : ℝ → ℍ := Hamilton.scalar R.
  Definition coherent (x : ℝ) : quaternion (complex x) = scalar x := refl _.
  Definition project (n : ℕ) :
    Complex.re (Quaternion.first (quaternion (complex (of_natural n)))) =
    Dedekind.rational (Rational.of_integer (Integer.of_nat n)) := refl _.
  Definition complex_ring := ComplexNumbers.ring R.
  Monomorphic Definition complex_field := ComplexNumbers.field R RealOrder.cone RealOrder.linear RealField.field.
  Definition quaternion_ring := Hamilton.ring R.
  Monomorphic Definition complex_inverse (x : ℂ) (p : unequal x (ComplexNumbers.zero R)) :=
    (ComplexNumbers.invert R RealOrder.cone RealOrder.linear RealField.field x p).1.
  Monomorphic Definition quaternion_inverse := Hamilton.inverse R RealOrder.cone RealOrder.linear RealField.field.
  Monomorphic Definition inverse_left := Hamilton.inverse_left R RealOrder.cone RealOrder.linear RealField.field.
  Monomorphic Definition inverse_right := Hamilton.inverse_right R RealOrder.cone RealOrder.linear RealField.field.
  Definition i := ComplexNumbers.i R.
  Definition j := Hamilton.j R.
  Definition k := Hamilton.k R.
End NumberLine.

Declare Scope real_scope.
Delimit Scope real_scope with real.
Infix "+" := CutAddition.add : real_scope.
Notation "- x" := (CutAddition.neg x) : real_scope.
Infix "-" := Differences.sub : real_scope.
Infix "*" := RealRing.mul : real_scope.
Notation "0" := CutAddition.zero : real_scope.
Notation "1" := CutAddition.one : real_scope.
Infix "<" := Dedekind.lt : real_scope.
Infix "≤" := Dedekind.le : real_scope.

Declare Scope complex_scope.
Delimit Scope complex_scope with complex.
Infix "+" := (ComplexNumbers.add R) : complex_scope.
Notation "- x" := (ComplexNumbers.neg R x) : complex_scope.
Infix "*" := (ComplexNumbers.mul R) : complex_scope.
Notation "0" := (ComplexNumbers.zero R) : complex_scope.
Notation "1" := (ComplexNumbers.one R) : complex_scope.

Declare Scope quaternion_scope.
Delimit Scope quaternion_scope with quaternion.
Infix "+" := (Hamilton.add R) : quaternion_scope.
Notation "- x" := (Hamilton.neg R x) : quaternion_scope.
Infix "*" := (Hamilton.mul R) : quaternion_scope.
Notation "0" := (Hamilton.zero R) : quaternion_scope.
Notation "1" := (Hamilton.one R) : quaternion_scope.
