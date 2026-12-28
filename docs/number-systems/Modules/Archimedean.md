# Archimedean

[Certified bisection of the interval from 1 to 2](../Bisection.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Archimedean.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Archimedean.
```

## Definitions and results

### iterate_from

[Line 4](../../../Mathematics/Arithmetic/Archimedean.v#L4) · definition

```text
∏ {X : Type}, (X → X) → X → ℕ → X
```

### least_index

[Line 9](../../../Mathematics/Arithmetic/Archimedean.v#L9) · definition

```text
∏ P : ℕ → HProp,
(∏ n : ℕ, decidable (P n))
→ exists_merely (HProp.carrier ∘ P) → ∑ i : ℕ, first_witness (HProp.carrier ∘ P) i
```

### Archimedean.index

[Line 22](../../../Mathematics/Arithmetic/Archimedean.v#L22) · definition

```text
ℤ → ℕ
```

### Archimedean.successor

[Line 23](../../../Mathematics/Arithmetic/Archimedean.v#L23) · definition

```text
∏ n : ℕ, Nat.succ n = (1 + n)%Z
```

### Archimedean.exceeds

[Line 25](../../../Mathematics/Arithmetic/Archimedean.v#L25) · definition

```text
∏ x : ℤ, IntegerOrder.positive (- x + Archimedean.index x)
```

### Archimedean.scaled

[Line 36](../../../Mathematics/Arithmetic/Archimedean.v#L36) · definition

```text
∏ x d : ℤ,
IntegerOrder.positive d → IntegerOrder.positive (- x * 1 + Archimedean.index x * d)
```

### Archimedean.natural

[Line 51](../../../Mathematics/Arithmetic/Archimedean.v#L51) · definition

```text
ℕ → ℚ
```

### Archimedean.upper

[Line 52](../../../Mathematics/Arithmetic/Archimedean.v#L52) · definition

```text
ℚ → HProp
```

### Archimedean.unbounded

[Line 53](../../../Mathematics/Arithmetic/Archimedean.v#L53) · definition

```text
∏ x : ℚ, Archimedean.upper x
```

### Archimedean.next

[Line 62](../../../Mathematics/Arithmetic/Archimedean.v#L62) · definition

```text
∏ n : ℕ,
Archimedean.natural (Nat.succ n) = (Rational.one + Archimedean.natural n)%Q
```

### Archimedean.grid

[Line 64](../../../Mathematics/Arithmetic/Archimedean.v#L64) · definition

```text
ℚ → ℚ → ℕ → ℚ
```

### Archimedean.grid_formula

[Line 65](../../../Mathematics/Arithmetic/Archimedean.v#L65) · definition

```text
∏ (a e : ℚ) (n : ℕ), Archimedean.grid a e n = (a + e * Archimedean.natural n)%Q
```

### Archimedean.beyond

[Line 74](../../../Mathematics/Arithmetic/Archimedean.v#L74) · definition

```text
∏ a b e : ℚ,
RationalOrder.positive e → exists_merely (λ n : ℕ ↦ (b < Archimedean.grid a e n)%Q)
```

## Notation in context

[Line 21](../../../Mathematics/Arithmetic/Archimedean.v#L21) · `Local Notation pos := IntegerOrder.positive.`
