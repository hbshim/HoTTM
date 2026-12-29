# 4 Number theory · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Algebra](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-algebra.md) · [Number systems →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md)

## 4.1 Division and Bézout

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md#41-division-and-b%C3%A9zout)

[`Division.divmod`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Division.v#L46) Signed quotient, natural remainder. The divisor must be nonzero.

```text
Division.divmod :
  ℤ → ∏ b : ℤ, (b = 0 → 0) → ℤ × ℕ
```

[`Euclidean.divmod_valid`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/EuclideanDomain.v#L118) $a=bq+r$ with $0\le r<|b|$, even when $a<0$.

```text
Euclidean.divmod_valid :
  ∏ (a b : ℤ) (nz : b = 0%Z → 0), Euclidean.valid a b (divmod a b nz)
```

[`integer_euclidean_domain`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/EuclideanDomain.v#L145) Magnitude is the Euclidean size.

```text
integer_euclidean_domain :
  EuclideanDomainStructure SignedRing.ring
```

[`SignedBezout.bezout`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L47) A gcd with coefficients $u,v$ for $ua+vb$.

```text
SignedBezout.bezout :
  ∏ a b : ℤ, BezoutGCD ring a b
```

## 4.2 Unique factorization

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md#42-unique-factorization)

[`integer_factorization`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L132) Factor a nonzero integer into a unit and irreducibles.

```text
integer_factorization :
  ∏ z : Integer, (z = of_nat 0 → 0) → Factorization integer_ring z
```

[`integer_factorization_permutation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L202) Match the factor indices, allowing associates.

```text
integer_factorization_permutation :
  ∏ (z : Integer) (f g : Factorization integer_ring z),
  (factor_count (Factorization.factors f) = factor_count (Factorization.factors g))
  × IndexMatching (associated integer_ring) (Factorization.factors f)
      (Factorization.factors g)
```

[`normalize_factorization`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerFactorization.v#L220) Pass to positive factors by absolute value.

```text
normalize_factorization :
  ∏ n : N, Factorization integer_ring (of_nat n) → NumericalFactorization n
```

[`fundamental_theorem_of_arithmetic`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L39) For $n>1$, mere existence of a prime factorization and uniqueness up to permutation.

```text
fundamental_theorem_of_arithmetic :
  ∏ n : N,
  (n > 1)%nat_compare → PropTrunc (NumericalFactorization n) × NumericalUniqueness n
```

## 4.3 Congruences

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Residues.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md#43-congruences)

[`residue_effective`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Residues.v#L54) For nonzero modulus, residue equality is congruence.

```text
residue_effective :
  ∏ m : N,
  unequal m 0 → ∏ a b : Integer, residue m a = residue m b ↔ modular_congruence m a b
```

[`residue_unit_coprime`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L32) A residue is invertible exactly when its representative is coprime to the modulus.

```text
residue_unit_coprime :
  ∏ m : N,
  unequal m 0
  → ∏ a : Integer,
    Divisibility.unit (residue_ring m) (residue m a) ↔ coprime a (of_nat m)
```

[`prime_residue_field`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L64) Modulo a prime, every nonzero class is a unit.

```text
prime_residue_field :
  ∏ p : N, natural_prime p → FieldStructure (residue_ring p)
```

[`euler_theorem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L10) $a^{\varphi(m)}\equiv1\pmod m$ for $m>0$ and $(a,m)=1$.

```text
euler_theorem :
  ∏ (m : N) (nz : unequal m 0) (a : Integer),
  coprime a (of_nat m)
  → modular_congruence m (ring_power integer_ring a (totient m nz)) (of_nat 1)
```

## 4.4 Fermat

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md#44-fermat)

[`fermat_little_nondivisible`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L29) $p\nmid a$ gives $a^{p-1}\equiv1\pmod p$ for prime $p$.

```text
fermat_little_nondivisible :
  ∏ p : N,
  natural_prime p
  → ∏ a : Integer,
    (divides integer_ring (of_nat p) a → 0)
    → modular_congruence p (ring_power integer_ring a (nat_pred p)) (of_nat 1)
```

[`fermat_little_theorem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L35) $a^p\equiv a\pmod p$ for every integer $a$, including multiples of $p$.

```text
fermat_little_theorem :
  ∏ p : N,
  natural_prime p
  → ∏ a : Integer, modular_congruence p (ring_power integer_ring a p) a
```

[`fermat_cube_obstruction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L151) $a^3+b^3=c^3$ is impossible when $3\nmid abc$.

```text
fermat_cube_obstruction :
  ∏ a b c : Integer,
  unequal (residue 3 (a ⊗ b ⊗ c)) (residue_natural 3 0)
  → unequal (a ⊗ a ⊗ a ⊕ b ⊗ b ⊗ b) (c ⊗ c ⊗ c)
```

See [finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-algebra.md#32-rings-and-fields) and [counting](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md)
