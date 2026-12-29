# 5 Number systems · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Number theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md) · [Real analysis →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md)

## 5.1 Two copies of the integers

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#51-two-copies-of-the-integers)

[`Integer.difference`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L48) Turn a pair of naturals into a signed value.

```text
Integer.difference :
  ℕ → ℕ → ℤ
```

[`Comparison.value`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L32) Read a signed integer as a formal difference.

```text
Comparison.value :
  ℤ → Integer
```

[`Comparison.equivalence`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L43) Normalization gives the inverse map.

```text
Comparison.equivalence :
  ℤ ≃ Integer
```

[`Comparison.value_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L122) Normalization and multiplication agree across the two presentations.

```text
Comparison.value_mul :
  ∏ x y : ℤ, Comparison.value (x * y) = Comparison.value x ⊗ Comparison.value y
```

[Division and Bézout](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md) use the signed presentation for computation.

## 5.2 Fractions and order

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#52-fractions-and-order)

[`Fraction.Fraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) Integer numerator, positive denominator.

```text
Fraction.Fraction :
  Type
```

[`Fractions.same`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L77) Cross multiplication forgets the presentation.

```text
Fractions.same :
  Fraction → Fraction → Type
```

[`Rational.eq_fraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L20) Equality in the quotient recovers the fraction relation.

```text
Rational.eq_fraction :
  ∏ a b : Fraction, Rational.value a = Rational.value b ↔ Fractions.same a b
```

[`RationalOrder.compare`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalOrder.v#L77) Compare rationals by the sign of the difference.

```text
RationalOrder.compare :
  ∏ x y : ℚ, (x = y) + ((x < y)%Q + (y < x)%Q)
```

[`Rational.inverse`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L112) Invert a nonzero rational.

```text
Rational.inverse :
  ∏ x : ℚ, (x = Rational.zero → 0) → Rational.ring
```

[`rational_extension`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L143) Extend the integer map to fractions by inverting denominators.

```text
rational_extension :
  ∏ {R : CommutativeRing},
  FieldStructure R
  → PositiveCone R → RingHom SignedRing.ring R → RingHom Rational.ring R
```

[`rational_extension_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L146) The integer values force the extension.

```text
rational_extension_unique :
  ∏ {R : CommutativeRing} (K : FieldStructure R) (P : PositiveCone R)
  (f : RingHom SignedRing.ring R) (g : RingHom Rational.ring R),
  (∏ z : ℤ, g z = f z) → rational_extension K P f = g
```

From here to [cuts and Cauchy names](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md), then back to the real scalars below.

## 5.3 Complex numbers

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#53-complex-numbers)

[`ComplexNumbers.i_squared`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L86) $i^2=-1$.

```text
ComplexNumbers.i_squared :
  ∏ R : CommutativeRing,
  ComplexNumbers.mul R (ComplexNumbers.i R) (ComplexNumbers.i R) =
  ComplexNumbers.neg R (ComplexNumbers.one R)
```

[`ComplexNumbers.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L47) $(x,y)\mapsto(x,-y)$.

```text
ComplexNumbers.conjugate :
  ∏ R : CommutativeRing, Complex R → Complex R
```

[`ComplexNumbers.norm_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L107) The squared norm $x^2+y^2$ is multiplicative.

```text
ComplexNumbers.norm_mul :
  ∏ (R : CommutativeRing) (x y : Complex R),
  ComplexNumbers.norm_squared R (ComplexNumbers.mul R x y) =
  CommutativeRing.mul R (ComplexNumbers.norm_squared R x)
    (ComplexNumbers.norm_squared R y)
```

[`ComplexNumbers.field`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L130) Conjugation and the squared norm give division over the ordered field.

```text
ComplexNumbers.field :
  ∏ (R : CommutativeRing) (P : PositiveCone R),
  LinearOrderStructure P → FieldStructure R → FieldStructure (ComplexNumbers.ring R)
```

## 5.4 Quaternions

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Quaternions.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#54-quaternions)

[`Hamilton.of_complex`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L46) Embed a complex number in the first coordinate of a complex pair.

```text
Hamilton.of_complex :
  ∏ R : CommutativeRing, ComplexNumbers.ring R → Quaternion R
```

[`Hamilton.ij`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L116) $ij=k$.

```text
Hamilton.ij :
  ∏ R : CommutativeRing, Hamilton.mul R (Hamilton.i R) (Hamilton.j R) = Hamilton.k R
```

[`Hamilton.ji`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L119) $ji=-k$. Order matters.

```text
Hamilton.ji :
  ∏ R : CommutativeRing,
  Hamilton.mul R (Hamilton.j R) (Hamilton.i R) = Hamilton.neg R (Hamilton.k R)
```

[`Hamilton.conjugate_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L128) $\overline{pq}=\bar q\bar p$.

```text
Hamilton.conjugate_mul :
  ∏ (R : CommutativeRing) (x y : Quaternion R),
  Hamilton.conjugate R (Hamilton.mul R x y) =
  Hamilton.mul R (Hamilton.conjugate R y) (Hamilton.conjugate R x)
```

[`Hamilton.product_norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L147) $\bar q q$ is scalar, the squared norm.

```text
Hamilton.product_norm :
  ∏ (R : CommutativeRing) (x : Quaternion R),
  Hamilton.mul R (Hamilton.conjugate R x) x =
  Hamilton.scalar R (Hamilton.norm_squared R x)
```

[`Hamilton.inverse_left`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L199) $q^{-1}q=1$ for $q\ne0$.

```text
Hamilton.inverse_left :
  ∏ (R : CommutativeRing) (P : PositiveCone R) (L : LinearOrderStructure P)
  (K : FieldStructure R) (x : Quaternion R) (h : unequal x (Hamilton.zero R)),
  Hamilton.mul R (Hamilton.inverse R P L K x h) x = Hamilton.one R
```

[`Hamilton.inverse_right`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L195) $qq^{-1}=1$ for $q\ne 0$.

```text
Hamilton.inverse_right :
  ∏ (R : CommutativeRing) (P : PositiveCone R) (L : LinearOrderStructure P)
  (K : FieldStructure R) (x : Quaternion R) (h : unequal x (Hamilton.zero R)),
  Hamilton.mul R x (Hamilton.inverse R P L K x h) = Hamilton.one R
```

## 5.5 Real-valued norms

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#55-real-valued-norms)

[`ComplexNorm.product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L30) Take square roots to get $|zw|=|z||w|$.

```text
ComplexNorm.product :
  ∏ x y : Complex R,
  ComplexNorm.norm (ComplexNumbers.mul R x y) =
  M (ComplexNorm.norm x) (ComplexNorm.norm y)
```

[`ComplexNorm.triangle`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L36) Controls the [distance on the real line](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md).

```text
ComplexNorm.triangle :
  ∏ x y : Complex R,
  le (ComplexNorm.norm (ComplexNumbers.add R x y))
    (add (ComplexNorm.norm x) (ComplexNorm.norm y))
```

[`QuaternionNorm.product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L63) Multiplicativity survives noncommutativity.

```text
QuaternionNorm.product :
  ∏ x y : Quaternion R,
  QuaternionNorm.norm (Hamilton.mul R x y) =
  M (QuaternionNorm.norm x) (QuaternionNorm.norm y)
```

[`QuaternionNorm.triangle`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L71) $|p+q|\le |p|+|q|$.

```text
QuaternionNorm.triangle :
  ∏ x y : Quaternion R,
  le (QuaternionNorm.norm (Hamilton.add R x y))
    (add (QuaternionNorm.norm x) (QuaternionNorm.norm y))
```

[`ComplexNorm.norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L19) $|x+iy|=\sqrt{x^2+y^2}$.

```text
ComplexNorm.norm :
  Complex R → D
```

[`ComplexNorm.definite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L25) Only the zero complex number has norm zero.

```text
ComplexNorm.definite :
  ∏ x : Complex R, ComplexNorm.norm x = zero → x = ComplexNumbers.zero R
```

[`ComplexNorm.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L28) Conjugation preserves complex norm.

```text
ComplexNorm.conjugate :
  ∏ x : Complex R,
  ComplexNorm.norm (ComplexNumbers.conjugate R x) = ComplexNorm.norm x
```

[`QuaternionNorm.norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L52) Take the square root of the sum of four coordinate squares.

```text
QuaternionNorm.norm :
  Quaternion R → D
```

[`QuaternionNorm.definite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L58) Only the zero quaternion has norm zero.

```text
QuaternionNorm.definite :
  ∏ x : Quaternion R, QuaternionNorm.norm x = zero → x = Hamilton.zero R
```

[`QuaternionNorm.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L61) Quaternion conjugation preserves norm.

```text
QuaternionNorm.conjugate :
  ∏ x : Quaternion R,
  QuaternionNorm.norm (Hamilton.conjugate R x) = QuaternionNorm.norm x
```

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md)
