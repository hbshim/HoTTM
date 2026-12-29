# CutProduct

[Multiplication from positive witnesses](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Multiplication.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v)

```text
Require Import HoTTM.Mathematics.Analysis.CutProduct.
```

## Definitions and results

### GroundProduct.positive_one

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L18) · definition

```text
O < I
```

### GroundProduct.comm

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L19) · definition

```text
∏ a b : Q, a * b = b * a
```

### GroundProduct.assoc

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L20) · definition

```text
∏ a b c : Q, a * b * c = a * (b * c)
```

### GroundProduct.positive

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L21) · definition

```text
∏ {a b : Q}, O < a → O < b → O < a * b
```

### GroundProduct.plus

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L24) · definition

```text
∏ {a b : Q}, O < a → O < b → O < a + b
```

### GroundProduct.mul

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L27) · definition

```text
∏ {x a b : Q}, O < x → a < b → x * a < x * b
```

### GroundProduct.right

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L29) · definition

```text
∏ {x a b : Q}, O < x → a < b → a * x < b * x
```

### GroundProduct.mul_le

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L31) · definition

```text
∏ {x a b : Q}, O < x → a ≤ b → x * a ≤ x * b
```

### GroundProduct.right_le

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L36) · definition

```text
∏ {x a b : Q}, O < x → a ≤ b → a * x ≤ b * x
```

### GroundProduct.nonzero

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L38) · definition

```text
∏ {x : Q}, O < x → x = O → 0
```

### GroundProduct.unit

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L40) · definition

```text
∏ {a : Q}, O < a → Divisibility.unit (Scale.ring line) a
```

### GroundProduct.divide

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L41) · definition

```text
Q → ∏ {a : Q}, O < a → R
```

### GroundProduct.cancel

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L42) · definition

```text
∏ (x : Q) {a : Q} (p : O < a), a * GroundProduct.divide x p = x
```

### GroundProduct.reflect

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L44) · definition

```text
∏ {x a b : Q}, O < x → x * a < x * b → a < b
```

### GroundProduct.quotient_positive

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L46) · definition

```text
∏ {x a : Q} (p : O < a), O < x → O < GroundProduct.divide x p
```

### PositiveProduct.nonnegative

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L54) · definition

```text
D → HProp
```

### PositiveProduct.positive

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L55) · definition

```text
D → HProp
```

### PositiveProduct.weak

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L56) · definition

```text
∏ x : D, PositiveProduct.positive x → PositiveProduct.nonnegative x
```

### PositiveProduct.cases

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L57) · definition

```text
∏ x : D,
PositiveProduct.nonnegative x → (PositiveProduct.positive x + (x = zero))%type
```

### PositiveProduct.above

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L64) · definition

```text
∏ (x : D) {a : Q},
PositiveProduct.positive x
→ L x a → exists_merely (λ b : Q ↦ (a ≤ b) × (O < b) × L x b)
```

### PositiveProduct.ceiling

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L72) · definition

```text
∏ x : D, exists_merely (λ a : Scale.ring line ↦ (O < a) × U x a)
```

### PositiveProduct.witness

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L80) · definition

```text
D → D → Q → Type
```

### PositiveProduct.product

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L82) · definition

```text
D → D → Subset Q
```

### PositiveProduct.include

[Line 83](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L83) · definition

```text
∏ (x y : D) {a b q : Q},
O < a → L x a → O < b → L y b → q ≤ a * b → PositiveProduct.product x y q
```

### PositiveProduct.mul

[Line 86](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L86) · definition

```text
D → D → D
```

### PositiveProduct.nonneg

[Line 108](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L108) · definition

```text
∏ x y : D, PositiveProduct.nonnegative (PositiveProduct.mul x y)
```

### PositiveProduct.strictly

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L109) · definition

```text
∏ x y : D,
PositiveProduct.positive x
→ PositiveProduct.positive y → PositiveProduct.positive (PositiveProduct.mul x y)
```

### PositiveProduct.comm

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L115) · definition

```text
∏ x y : D, PositiveProduct.mul x y = PositiveProduct.mul y x
```

### PositiveProduct.mul_zero

[Line 124](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L124) · definition

```text
∏ x : D, PositiveProduct.mul x zero = zero
```

### PositiveProduct.zero_mul

[Line 130](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L130) · definition

```text
∏ x : D, PositiveProduct.mul zero x = zero
```

### PositiveProduct.extract

[Line 131](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L131) · definition

```text
∏ x y : D,
PositiveProduct.positive x
→ PositiveProduct.positive y
  → ∏ {q : Q},
    L (PositiveProduct.mul x y) q → PropTrunc (PositiveProduct.witness x y q)
```

### PositiveProduct.mul_one

[Line 139](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L139) · definition

```text
∏ x : D, PositiveProduct.nonnegative x → PositiveProduct.mul x one = x
```

### PositiveProduct.assoc_le

[Line 156](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L156) · definition

```text
∏ x y z : D,
Dedekind.le (PositiveProduct.mul (PositiveProduct.mul x y) z)
  (PositiveProduct.mul x (PositiveProduct.mul y z))
```

### PositiveProduct.assoc

[Line 165](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L165) · definition

```text
∏ x y z : D,
PositiveProduct.mul (PositiveProduct.mul x y) z =
PositiveProduct.mul x (PositiveProduct.mul y z)
```

### PositiveProduct.expand

[Line 172](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L172) · definition

```text
∏ x y z : D,
PositiveProduct.positive y
→ PositiveProduct.positive z
  → Dedekind.le (PositiveProduct.mul x (add y z))
      (add (PositiveProduct.mul x y) (PositiveProduct.mul x z))
```

### PositiveProduct.combine

[Line 191](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L191) · definition

```text
∏ x y z : D,
PositiveProduct.positive x
→ PositiveProduct.positive y
  → PositiveProduct.positive z
    → Dedekind.le (add (PositiveProduct.mul x y) (PositiveProduct.mul x z))
        (PositiveProduct.mul x (add y z))
```

### PositiveProduct.distrib

[Line 210](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L210) · definition

```text
∏ x y z : D,
PositiveProduct.nonnegative x
→ PositiveProduct.nonnegative y
  → PositiveProduct.nonnegative z
    → PositiveProduct.mul x (add y z) =
      add (PositiveProduct.mul x y) (PositiveProduct.mul x z)
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L7) · `Local Notation R := RationalScale.ring.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L8) · `Local Notation D := Dedekind.Real.Real.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L9) · `Local Notation L := Dedekind.Real.lower.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L10) · `Local Notation U := Dedekind.upper.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L11) · `Local Notation O := Ground.zero.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L12) · `Local Notation I := Ground.one.`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L13) · `Local Notation down := Dedekind.Real.down.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L14) · `Local Notation round := Dedekind.Real.round.`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v#L15) · `Local Notation incl := Dedekind.rational.`
