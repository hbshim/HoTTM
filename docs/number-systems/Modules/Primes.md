# Primes

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Primes.
```

## Definitions and results

### irreducible_abs_factors

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L9) · definition

```text
∏ p : Integer,
irreducible integer_ring p
→ ∏ a b : N, absolute p = a * b → ((a = 1) + (b = 1))%type
```

### abs_irreducible_prime

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L25) · definition

```text
∏ p : Integer, irreducible integer_ring p → natural_prime (absolute p)
```

### natural_prime_irreducible

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L34) · definition

```text
∏ n : N, natural_prime n → irreducible integer_ring (of_nat n)
```

### abs_associated

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L48) · definition

```text
∏ a b : Integer, associated integer_ring a b → absolute a = absolute b
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Primes.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
