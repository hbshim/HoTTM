(** The coordinate laws are paths over arbitrary scalars. *)
From HoTTM.Mathematics Require Import Algebra.Quaternions Arithmetic.RationalOrder.
Section Scalars.
  Context (R : CommutativeRing) (P : PositiveCone R) (L : LinearOrderStructure P)
    (K : FieldStructure R).
  Example complex_field : FieldStructure (ComplexNumbers.ring R) := ComplexNumbers.field R P L K.
  Example square : ComplexNumbers.mul R (ComplexNumbers.i R) (ComplexNumbers.i R) =
    ComplexNumbers.neg R (ComplexNumbers.one R) := ComplexNumbers.i_squared R.
  Example forward : Hamilton.mul R (Hamilton.i R) (Hamilton.j R) = Hamilton.k R := Hamilton.ij R.
  Example reverse : Hamilton.mul R (Hamilton.j R) (Hamilton.i R) = Hamilton.neg R (Hamilton.k R) :=
    Hamilton.ji R.
  Example noncommuting : Hamilton.mul R (Hamilton.i R) (Hamilton.j R) =
    Hamilton.mul R (Hamilton.j R) (Hamilton.i R) → Zero := Hamilton.noncommutative R P.
  Example division (x : Quaternion R) (p : unequal x (Hamilton.zero R)) :
    Hamilton.mul R (Hamilton.inverse R P L K x p) x = Hamilton.one R :=
    Hamilton.inverse_left R P L K x p.
  Example norm (x y : Quaternion R) :
    Hamilton.norm_squared R (Hamilton.mul R x y) =
    CommutativeRing.mul R (Hamilton.norm_squared R x) (Hamilton.norm_squared R y) :=
    Hamilton.norm_mul R x y.
End Scalars.
Local Open Scope rational_scope.
Example coordinates (x : ℚ) :
  Complex.re (Quaternion.first (Hamilton.scalar Rational.ring x)) = x := refl _.
Example components :
  Complex.im (Quaternion.second (Hamilton.k Rational.ring)) = Rational.one := refl _.
