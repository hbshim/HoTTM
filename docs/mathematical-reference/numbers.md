# 5 Number systems

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Number theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md) · [Real analysis →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md)

## 5.1 Two copies of the integers

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#51-two-copies-of-the-integers)

[`Integer.difference`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L48) Turn a pair of naturals into a signed value.

[`Comparison.value`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L32) Read a signed integer as a formal difference.

[`Comparison.equivalence`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L43) Normalization gives the inverse map.

[`Comparison.value_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L122) Normalization and multiplication agree across the two presentations.

[Division and Bézout](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md) use the signed presentation for computation.

## 5.2 Fractions and order

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#52-fractions-and-order)

[`Fraction.Fraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) Integer numerator, positive denominator.

[`Fractions.same`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L77) Cross multiplication forgets the presentation.

[`Rational.eq_fraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L20) Equality in the quotient recovers the fraction relation.

[`RationalOrder.compare`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalOrder.v#L77) Compare rationals by the sign of the difference.

[`Rational.inverse`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L112) Invert a nonzero rational.

[`rational_extension`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L143) Extend the integer map to fractions by inverting denominators.

[`rational_extension_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L146) The integer values force the extension.

From here to [cuts and Cauchy names](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md), then back to the real scalars below.

## 5.3 Complex numbers

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#53-complex-numbers)

[`ComplexNumbers.i_squared`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L86) $i^2=-1$.

[`ComplexNumbers.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L47) $(x,y)\mapsto(x,-y)$.

[`ComplexNumbers.norm_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L107) The squared norm $x^2+y^2$ is multiplicative.

[`ComplexNumbers.field`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L130) Conjugation and the squared norm give division over the ordered field.

## 5.4 Quaternions

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Quaternions.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#54-quaternions)

[`Hamilton.of_complex`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L46) Embed a complex number in the first coordinate of a complex pair.

[`Hamilton.ij`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L116) $ij=k$.

[`Hamilton.ji`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L119) $ji=-k$. Order matters.

[`Hamilton.conjugate_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L128) $\overline{pq}=\bar q\bar p$.

[`Hamilton.product_norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L147) $\bar q q$ is scalar, the squared norm.

[`Hamilton.inverse_left`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L199) $q^{-1}q=1$ for $q\ne0$.

[`Hamilton.inverse_right`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v#L195) $qq^{-1}=1$ for $q\ne 0$.

## 5.5 Real-valued norms

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#55-real-valued-norms)

[`ComplexNorm.product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L30) Take square roots to get $|zw|=|z||w|$.

[`ComplexNorm.triangle`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L36) Controls the [distance on the real line](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md).

[`QuaternionNorm.product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L63) Multiplicativity survives noncommutativity.

[`QuaternionNorm.triangle`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L71) $|p+q|\le |p|+|q|$.

[`ComplexNorm.norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L19) $|x+iy|=\sqrt{x^2+y^2}$.

[`ComplexNorm.definite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L25) Only the zero complex number has norm zero.

[`ComplexNorm.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L28) Conjugation preserves complex norm.

[`QuaternionNorm.norm`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L52) Take the square root of the sum of four coordinate squares.

[`QuaternionNorm.definite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L58) Only the zero quaternion has norm zero.

[`QuaternionNorm.conjugate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L61) Quaternion conjugation preserves norm.

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md)
