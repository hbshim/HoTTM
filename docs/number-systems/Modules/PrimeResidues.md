# PrimeResidues

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/PrimeResidues.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.PrimeResidues.
```

## Definitions and results

### coprime

[Line 10](../../../Mathematics/Arithmetic/PrimeResidues.v#L10) · definition

```text
Integer → Integer → Type
```

### coprime_gcd_unit

[Line 11](../../../Mathematics/Arithmetic/PrimeResidues.v#L11) · definition

```text
∏ (a b : Integer) (d : BezoutGCD integer_ring a b),
coprime a b ↔ Divisibility.unit integer_ring (BezoutGCD.gcd d)
```

### coprime_normalized_gcd

[Line 24](../../../Mathematics/Arithmetic/PrimeResidues.v#L24) · definition

```text
∏ a b : Integer, coprime a b ↔ absolute (BezoutGCD.gcd (integer_bezout a b)) = 1
```

### residue_unit_coprime

[Line 31](../../../Mathematics/Arithmetic/PrimeResidues.v#L31) · definition

```text
∏ m : N,
unequal m 0
→ ∏ a : Integer,
  Divisibility.unit (residue_ring m) (residue m a) ↔ coprime a (of_nat m)
```

### totient

[Line 46](../../../Mathematics/Arithmetic/PrimeResidues.v#L46) · definition

```text
∏ m : N, unequal m 0 → N
```

### prime_coprime

[Line 49](../../../Mathematics/Arithmetic/PrimeResidues.v#L49) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer, (divides integer_ring (of_nat p) a → 0) → coprime a (of_nat p)
```

### prime_residue_field

[Line 62](../../../Mathematics/Arithmetic/PrimeResidues.v#L62) · definition

```text
∏ p : N, natural_prime p → FieldStructure (residue_ring p)
```

## Notation in context

[Line 2](../../../Mathematics/Arithmetic/PrimeResidues.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/Arithmetic/PrimeResidues.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
