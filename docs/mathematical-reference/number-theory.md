# 4 Number theory

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Algebra](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/algebra.md) · [Number systems →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md)

## 4.1 Division and Bézout

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md#41-division-and-b%C3%A9zout)

[`Division.divmod`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Division.v#L46) Signed quotient, natural remainder. The divisor must be nonzero.

[`Euclidean.divmod_valid`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/EuclideanDomain.v#L118) $a=bq+r$ with $0\le r<|b|$, even when $a<0$.

[`integer_euclidean_domain`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/EuclideanDomain.v#L145) Magnitude is the Euclidean size.

[`SignedBezout.bezout`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L47) A gcd with coefficients $u,v$ for $ua+vb$.

## 4.2 Unique factorization

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md#42-unique-factorization)

[`integer_factorization`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L132) Factor a nonzero integer into a unit and irreducibles.

[`integer_factorization_permutation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L202) Match the factor indices, allowing associates.

[`normalize_factorization`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L220) Pass to positive factors by absolute value.

[`fundamental_theorem_of_arithmetic`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L39) For $n>1$, mere existence of a prime factorization and uniqueness up to permutation.

## 4.3 Congruences

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Residues.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md#43-congruences)

[`residue_effective`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Residues.v#L54) For nonzero modulus, residue equality is congruence.

[`residue_unit_coprime`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L32) A residue is invertible exactly when its representative is coprime to the modulus.

[`prime_residue_field`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L64) Modulo a prime, every nonzero class is a unit.

[`euler_theorem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L10) $a^{\varphi(m)}\equiv1\pmod m$ for $m>0$ and $(a,m)=1$.

## 4.4 Fermat

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md#44-fermat)

[`fermat_little_nondivisible`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L29) $p\nmid a$ gives $a^{p-1}\equiv1\pmod p$ for prime $p$.

[`fermat_little_theorem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L35) $a^p\equiv a\pmod p$ for every integer $a$, including multiples of $p$.

[`fermat_cube_obstruction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L151) $a^3+b^3=c^3$ is impossible when $3\nmid abc$.

See [finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/algebra.md#32-rings-and-fields) and [counting](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md)
