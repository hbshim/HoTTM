# LeastWitness

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.LeastWitness.
```

## Definitions and results

### nat_le_prop

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L6) · definition

```text
∏ a b : N, is_prop (a ≤ b)
```

### first_witness

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L11) · definition

```text
(N → Type) → N → Type
```

### first_below

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L12) · definition

```text
∏ P : N → Type,
(∏ i : N, decidable (P i))
→ ∏ n : N,
  ((∑ i : N, (n > i)%nat_compare × first_witness P i) +
   ((∑ i : N, (n > i)%nat_compare × P i) → 0))%type
```

### le_transitive

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L27) · definition

```text
∏ {a b c : N}, a ≤ b → b ≤ c → a ≤ c
```

### first_unique

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L29) · definition

```text
∏ P : N → HProp, is_prop (∑ n : N, first_witness (HProp.carrier ∘ P) n)
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/LeastWitness.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
