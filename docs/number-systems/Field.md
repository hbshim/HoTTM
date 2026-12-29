# The ordered field of cuts

Which rationals should lie below $1/x$ when $x>0$? A sufficient test is to exhibit an upper rational bound $b$ on $x$ with $bq<1$. For positive $q$ this implies $xq<1$. It works for zero and all negative rationals as well, since any such $b$ is positive. Taking the mere existence of this witness defines the lower set of the reciprocal.

## From a sign to a unit

```rocq
From HoTTM.Mathematics.Analysis Require Import RealField.
Local Opaque RationalScale.line RealRing.mul CutAddition.add CutAddition.neg.
Section Division.
  Context (x z : Dedekind.Real.Real) (right_inverse : RealRing.mul x z = CutAddition.one).
  Example cancel_nonzero (y : Dedekind.Real.Real) :
    RealRing.mul (RealRing.mul y x) z = y.
  Proof.
    rewrite (RealRing.assoc y x z).
    rewrite right_inverse.
    exact (RealRing.mul_one y).
  Defined.
End Division.
About RealField.inverse_law.
About RealOrder.strict.
About RealOrder.weak.
About RealField.field.
Print Assumptions RealField.inverse_law.
Print Assumptions RealOrder.lower_inclusion.
Print Assumptions RealOrder.weak.
```

To cancel a nonzero $x$, take $z$ to be `RealField.inverse x h` for a proof $h$ that $x$ is nonzero. The equation required by `cancel_nonzero` is exactly `RealField.inverse_law x h`. Proving cancellation for any supplied right inverse keeps the division construction out of the associativity rewrite.

The [positive product](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Multiplication.md) of a positive cut and this reciprocal is one. For the upper estimate, a positive rational witness $a<x$ is smaller than the upper bound $b$ used to admit $q$ into the reciprocal. Thus $aq<bq<1$. For the opposite inclusion the task is to fit a product above each rational strictly below one. This is where [the squeeze lemma](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/Reciprocal.md#reciprocalsqueeze) is used.

`RealField.invert` splits on the sign of $x$. The nonzero premise rules out equality. When $x$ is negative the construction inverts $-x$ and negates that inverse. The sign split uses classical logic. Do not expect this inverse to reduce in the way the [locator](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) does. The returned unit packages an inverse with its proof. `inverse_law` orients the equation for rewriting a product to one.

`RealOrder.strict` and `RealOrder.weak` relate the ring order and the original cut order. They allow a proof that began with a statement about rational lower sets to use the ordered-ring interface without silently changing its meaning.

Why is [lower inclusion](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/RealOrder.md#realorderlower_inclusion) constructive? Suppose $y<x$ is impossible and $q$ is below $x$. Round $q$ up to $r$ still below $x$. Locatedness of $y$ gives the mere alternative $q<y$ or $y<r$. The second would give $y<x$ using $r$, so the first holds. The goal is membership in a lower set, a proposition. No choice of an answer for every gap was extracted. The ring formulation `RealOrder.weak` also uses the identification of the ring order with the cut order. Its dependencies still include excluded middle.

## Instantiating the two algebras

```rocq
From HoTTM.Mathematics.Algebra Require Import Quaternions.
Local Notation R := RealRing.ring.
Local Notation P := RealOrder.cone.
Local Notation L := RealOrder.linear.
Local Notation K := RealField.field.
Definition complex_field_over_cuts := ComplexNumbers.field R P L K.
Example ordered_products :
  Hamilton.mul R (Hamilton.i R) (Hamilton.j R) =
  Hamilton.mul R (Hamilton.j R) (Hamilton.i R) → Zero :=
  Hamilton.noncommutative R P.
Section HamiltonDivision.
  Context (z : Quaternion.Quaternion R) (h : unequal z (Hamilton.zero R)).
  Definition inv := Hamilton.inverse R P L K z h.
  Example right : Hamilton.mul R z inv = Hamilton.one R :=
    Hamilton.inverse_right R P L K z h.
  Example left : Hamilton.mul R inv z = Hamilton.one R :=
    Hamilton.inverse_left R P L K z h.
End HamiltonDivision.
Print Assumptions complex_field_over_cuts.
Print Assumptions left.
```

The first argument fixes the carrier and both operations. The cone and linear order supply the positivity argument for a sum of squares. The last argument provides scalar division. The proof distinguishing $ij$ from $ji$ already works with the cone alone. Both inverse laws keep the nonzero proof explicit. The [plane](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) and [quaternion](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Quaternions.md) chapters derive the identities over a variable ring so the same reasoning can be reused.

[Real order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/RealOrder.md) · [Real field](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/RealField.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
