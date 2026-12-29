# SignedProduct

[Multiplication from positive witnesses](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Multiplication.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v)

```text
Require Import HoTTM.Mathematics.Analysis.SignedProduct.
```

## Definitions and results

### RealRing.row

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L17) · definition

```text
D → D → D
```

### RealRing.row_law

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L18) · definition

```text
∏ u : D, nn u → Differences.on_cone (PositiveProduct.mul u)
```

### RealRing.row_add

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L20) · definition

```text
∏ u : D, nn u → Differences.additive (RealRing.row u)
```

### RealRing.row_on

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L21) · definition

```text
∏ u x : D, nn u → nn x → RealRing.row u x = PositiveProduct.mul u x
```

### RealRing.column

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L23) · definition

```text
D → D → D
```

### RealRing.column_law

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L24) · theorem

```text
∏ y : D, Differences.on_cone (RealRing.column y)
```

### RealRing.mul

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L33) · definition

```text
D → D → D
```

### RealRing.right_add

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L34) · definition

```text
∏ x : D, Differences.additive (RealRing.mul x)
```

### RealRing.left_add

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L37) · definition

```text
∏ y : D, Differences.additive (λ x : D ↦ RealRing.mul x y)
```

### RealRing.mul_nn

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L38) · definition

```text
∏ x y : D, nn x → nn y → RealRing.mul x y = PositiveProduct.mul x y
```

### RealRing.comm

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L41) · theorem

```text
∏ x y : D, RealRing.mul x y = RealRing.mul y x
```

### RealRing.mul_one

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L47) · theorem

```text
∏ x : D, RealRing.mul x one = x
```

### RealRing.compose

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L52) · definition

```text
∏ f g : D → D,
Differences.additive f → Differences.additive g → Differences.additive (f ∘ g)
```

### RealRing.assoc

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L54) · theorem

```text
∏ x y z : D, RealRing.mul (RealRing.mul x y) z = RealRing.mul x (RealRing.mul y z)
```

### RealRing.ring

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L65) · definition

```text
CommutativeRing
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L9) · `Local Notation O := Ground.zero.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L11) · `Local Notation pos := PositiveProduct.positive.`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v#L15) · `Local Notation m := PositiveProduct.mul.`
