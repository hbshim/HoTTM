# PrimeResidues

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.PrimeResidues.
```

## Definitions and results

### coprime

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L10) · definition

```text
Integer → Integer → Type
```

### coprime_gcd_unit

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L11) · definition

```text
∏ (a b : Integer) (d : BezoutGCD integer_ring a b),
coprime a b ↔ Divisibility.unit integer_ring (BezoutGCD.gcd d)
```

### coprime_normalized_gcd

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L24) · definition

```text
∏ a b : Integer, coprime a b ↔ absolute (BezoutGCD.gcd (integer_bezout a b)) = 1
```

### residue_unit_coprime

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L32) · definition

```text
∏ m : N,
unequal m 0
→ ∏ a : Integer,
  Divisibility.unit (residue_ring m) (residue m a) ↔ coprime a (of_nat m)
```

### totient

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L47) · definition

```text
∏ m : N, unequal m 0 → N
```

### prime_coprime

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L50) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer, (divides integer_ring (of_nat p) a → 0) → coprime a (of_nat p)
```

### prime_residue_field

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L64) · definition

```text
∏ p : N, natural_prime p → FieldStructure (residue_ring p)
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/PrimeResidues.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
