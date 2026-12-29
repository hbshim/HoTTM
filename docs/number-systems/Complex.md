# A square root of minus one

Build a pair $(a,b)$ over a commutative ring $R$ and interpret it as $a+bi$. The multiplication rule
$$
(a,b)(c,d)=(ac-bd,ad+bc)
$$
is forced by distributivity and $i^2=-1$. Positivity plays no part in defining this multiplication. The first place we need order is in excluding a nontrivial zero of the sum of two squares.

## Working over a ring

```rocq
From HoTTM.Mathematics.Algebra Require Import Complex.
Import ComplexNumbers.
Section Plane.
  Context (R : CommutativeRing).
  Example imaginary_unit : mul R (i R) (i R) = neg R (one R) :=
    i_squared R.
  Example twice (z : Complex.Complex R) :
    conjugate R (conjugate R z) = z := involution R z.
  Example times_conjugate (z : Complex.Complex R) :
    mul R z (conjugate R z) = scalar R (norm_squared R z) :=
    norm_product R z.
  Check norm_mul.
End Plane.
```

The projection proof of the first equality computes the two coordinates and simplifies the zero and unit terms with the ring laws. Use `ComplexNumbers.ext` when proving similar equalities. Projection reduces on a constructed pair. Simplification of products over a variable ring generally needs a path.

Write $N(z)=a^2+b^2$. To prove $N(zw)=N(z)N(w)$, first embed the scalar equality as an equality of pairs. Use the conjugate product formula twice. Commutativity permits rearranging $zw\bar z\bar w$ as $(z\bar z)(w\bar w)$. Scalar multiplication and injectivity of the scalar inclusion finish the proof. The object here is a *squared* norm. Taking a nonnegative square root is a further operation on the base.

## Inverting a pair

```rocq
Check Squares.component.
Check ComplexNumbers.definite.
Check ComplexNumbers.invert.
Check ComplexNumbers.field.
Print Assumptions Squares.component.
```

Over an ordered field, a sum of nonnegative elements can vanish only when both vanish. Applied to $a^2+b^2$, the component lemma gives $a=0$. Swap the summands to get $b=0$. Thus $z\ne0$ makes $N(z)$ invertible. The candidate inverse is $\bar z$ times the scalar $N(z)^{-1}$. Associativity and the conjugate product formula verify it. This avoids deciding which coordinate is nonzero.

These results are parameterized by the base structure. Specializing them to a particular real construction requires an actual field structure, cone and order on that carrier. The order of multiplication in the proof is also worth keeping in view for quaternions, where conjugation reverses products.

[Hamilton arithmetic](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Quaternions.md) · [One carrier, two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Specialization to cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md#instantiating-the-two-algebras) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
