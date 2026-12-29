# CutDifferences

[Multiplication from positive witnesses](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Multiplication.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v)

```text
Require Import HoTTM.Mathematics.Analysis.CutDifferences.
```

## Definitions and results

### Differences.nonnegative_zero

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L14) · definition

```text
nn zero
```

### Differences.nonnegative_one

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L15) · definition

```text
nn one
```

### Differences.add_le

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L16) · theorem

```text
∏ {x y z w : D},
Dedekind.le x z → Dedekind.le y w → Dedekind.le (add x y) (add z w)
```

### Differences.nonnegative_sum

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L22) · definition

```text
∏ {x y : D}, nn x → nn y → nn (add x y)
```

### Differences.nonpositive

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L24) · theorem

```text
∏ x : D, (pos x → 0) → nn (neg x)
```

### Differences.signs

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L29) · theorem

```text
∏ x : D, (nn x + nn (neg x))%type
```

### Differences.cancel

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L35) · definition

```text
∏ a x y : D, add x a = add y a → x = y
```

### Differences.swap

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L37) · definition

```text
∏ a b c : D, add a (add b c) = add b (add a c)
```

### Differences.interchange

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L39) · definition

```text
∏ a b c d : D, add (add a b) (add c d) = add (add a c) (add b d)
```

### Differences.sub

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L42) · definition

```text
D → D → D
```

### Differences.undo

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L43) · definition

```text
∏ x y : D, add (Differences.sub x y) y = x
```

### Differences.sub_zero

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L45) · definition

```text
∏ x : D, Differences.sub x zero = x
```

### Differences.sub_sum

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L46) · theorem

```text
∏ a b c d : D,
Differences.sub (add a c) (add b d) =
add (Differences.sub a b) (Differences.sub c d)
```

### Differences.balance

[Line 53](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L53) · theorem

```text
∏ a b c d : D, Differences.sub a b = Differences.sub c d ↔ add a d = add c b
```

### Differences.split

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L62) · theorem

```text
∏ x : D, ∑ a b : D, nn a × nn b × (x = Differences.sub a b)
```

### Differences.extension

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L70) · definition

```text
(D → D) → D → D
```

### Differences.additive

[Line 71](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L71) · definition

```text
(D → D) → Type
```

### Differences.on_cone

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L72) · definition

```text
(D → D) → Type
```

### Differences.extend_sub

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L73) · theorem

```text
∏ f : D → D,
Differences.on_cone f
→ ∏ x a b : D,
  nn a
  → nn b
    → x = Differences.sub a b
      → Differences.extension f x = Differences.sub (f a) (f b)
```

### Differences.extend_add

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L79) · theorem

```text
∏ f : D → D, Differences.on_cone f → Differences.additive (Differences.extension f)
```

### Differences.extend_nonnegative

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L87) · theorem

```text
∏ f : D → D,
Differences.on_cone f → ∏ x : D, nn x → Differences.extension f x = f x
```

### Differences.preserve_sub

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L96) · definition

```text
∏ f : D → D,
Differences.additive f
→ ∏ a b : D, f (Differences.sub a b) = Differences.sub (f a) (f b)
```

### Differences.agree

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L99) · theorem

```text
∏ f g : D → D,
Differences.additive f
→ Differences.additive g → (∏ x : D, nn x → f x = g x) → ∏ x : D, f x = g x
```

### Differences.difference_additive

[Line 108](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L108) · definition

```text
∏ f g : D → D,
Differences.additive f
→ Differences.additive g
  → Differences.additive (λ x : D ↦ Differences.sub (f x) (g x))
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L9) · `Local Notation O := Ground.zero.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutDifferences.v#L11) · `Local Notation pos := PositiveProduct.positive.`
