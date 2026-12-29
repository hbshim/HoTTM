# NormLaws

[From squared norms to the triangle inequality](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v)

```text
Require Import HoTTM.Mathematics.Analysis.NormLaws.
```

## Definitions and results

### NormLaws.nonneg

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L13) · definition

```text
∏ {x : D}, Squares.nonnegative P x → nn x
```

### NormLaws.square_nonnegative

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L15) · definition

```text
∏ x : D, nn (M x x)
```

### NormLaws.transitive

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L16) · definition

```text
∏ {x y z : D}, le x y → le y z → le x z
```

### NormLaws.plus_right

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L17) · definition

```text
∏ x y : D, nn y → le x (add x y)
```

### NormLaws.monotone

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L22) · definition

```text
∏ {x y : D}, le x y → le (sqrt x) (sqrt y)
```

### NormLaws.component

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L28) · definition

```text
∏ x y : D, le (M x x) y → le x (sqrt y)
```

### NormLaws.expansion

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L37) · definition

```text
∏ a b : D, M (add a b) (add a b) = add (add (M a a) (M b b)) (add (M a b) (M a b))
```

### NormLaws.triangle

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L45) · theorem

```text
∏ x y d : D,
nn x
→ nn y
  → le d (sqrt (M x y))
    → le (sqrt (add (add x y) (add d d))) (add (sqrt x) (sqrt y))
```

### NormLaws.definite

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L57) · definition

```text
∏ x : D, nn x → sqrt x = zero → x = zero
```

## Notation in context

[Line 5](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L5) · `Local Notation D := Dedekind.Real.Real.`

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L6) · `Local Notation R := RealRing.ring.`

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L7) · `Local Notation P := RealOrder.cone.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L8) · `Local Notation T := RealOrder.linear.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L9) · `Local Notation M := RealRing.mul.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/NormLaws.v#L11) · `Local Notation le := Dedekind.le.`
