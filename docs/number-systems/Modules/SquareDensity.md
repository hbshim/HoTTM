# SquareDensity

[Taking a nonnegative square root](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Roots.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v)

```text
Require Import HoTTM.Mathematics.Analysis.SquareDensity.
```

## Definitions and results

### SquareDensity.increase

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L18) · definition

```text
∏ (x : Q) {a : Q}, O < a → x < x + a
```

### SquareDensity.increase_left

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L20) · definition

```text
∏ (x : Q) {a : Q}, O < a → x < a + x
```

### SquareDensity.monotone

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L22) · definition

```text
∏ {a b : Q}, O < a → a < b → a * a < b * b
```

### SquareDensity.weak

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L24) · definition

```text
∏ {a b : Q}, O < a → a ≤ b → a * a ≤ b * b
```

### SquareDensity.reflect_square

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L26) · definition

```text
∏ {a b : Q}, O < b → a * a < b * b → a < b
```

### SquareDensity.large

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L28) · definition

```text
∏ {r : Q}, O < r → r < (r + I) * (r + I)
```

### SquareDensity.expansion

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L34) · theorem

```text
∏ x d : Q, (x + d) * (x + d) = x * x + (x + x + d) * d
```

### SquareDensity.grid

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L44) · definition

```text
Q → ℕ → R
```

### SquareDensity.grid_nonnegative

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L45) · definition

```text
∏ d : Q, O < d → ∏ n : ℕ, O ≤ SquareDensity.grid d n
```

### SquareDensity.beyond

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L49) · definition

```text
∏ d : Q, O < d → ∏ b : Q, exists_merely (λ n : ℕ ↦ b < SquareDensity.grid d n)
```

### SquareDensity.dense

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L60) · theorem

```text
∏ q r : Q,
O < q
→ q < r
  → exists_merely (λ a : Scale.ring line ↦ (O < a) × (q < a * a) × (a * a < r))
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L7) · `Local Notation R := RationalScale.ring.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L8) · `Local Notation D := Dedekind.Real.Real.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L9) · `Local Notation L := Dedekind.Real.lower.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L10) · `Local Notation U := Dedekind.upper.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L11) · `Local Notation O := Ground.zero.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L12) · `Local Notation I := Ground.one.`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L13) · `Local Notation down := Dedekind.Real.down.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L14) · `Local Notation round := Dedekind.Real.round.`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareDensity.v#L15) · `Local Notation incl := Dedekind.rational.`
