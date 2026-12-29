# FundamentalTheoremOfArithmetic

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v)

```text
Require Import HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.
```

## Definitions and results

### integers_are_a_unique_factorization_domain

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L9) · definition

```text
UniqueFactorizationDomainStructure integer_ring
```

### numerical_factorization_from_ufd

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L22) · definition

```text
UniqueFactorizationDomainStructure integer_ring
→ ∏ n : N,
  (n > 1)%nat_compare
  → PropTrunc (NumericalFactorization n) × NumericalUniqueness n
```

### fundamental_theorem_of_arithmetic

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L39) · definition

```text
∏ n : N,
(n > 1)%nat_compare → PropTrunc (NumericalFactorization n) × NumericalUniqueness n
```

### positive_integer_factorization

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L43) · definition

```text
∏ z : Integer,
integer_lt (of_nat 1) z
→ (z = of_nat (absolute z))
  × (PropTrunc (NumericalFactorization (absolute z))
     × NumericalUniqueness (absolute z))
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
