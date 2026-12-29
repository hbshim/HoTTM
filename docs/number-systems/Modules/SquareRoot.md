# SquareRoot

[Taking a nonnegative square root](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Roots.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v)

```text
Require Import HoTTM.Mathematics.Analysis.SquareRoot.
```

## Definitions and results

### RealRoot.lower

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L20) · definition

```text
D → Q → HProp
```

### RealRoot.intro

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L22) · definition

```text
∏ (x : D) {q a : Q}, q < a → O < a → L x (a * a) → RealRoot.lower x q
```

### RealRoot.sqrt

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L24) · definition

```text
D → D
```

### RealRoot.nonnegative

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L43) · definition

```text
∏ x : D, PositiveProduct.nonnegative (RealRoot.sqrt x)
```

### RealRoot.square_lower

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L44) · definition

```text
∏ (x : D) {q : Q}, O < q → L (RealRoot.sqrt x) q → L x (q * q)
```

### RealRoot.lower_square

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L50) · definition

```text
∏ (x : D) {q : Q}, O < q → L x (q * q) → L (RealRoot.sqrt x) q
```

### RealRoot.square

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L58) · theorem

```text
∏ x : D,
PositiveProduct.nonnegative x
→ RealRing.mul (RealRoot.sqrt x) (RealRoot.sqrt x) = x
```

### RealRoot.of_square

[Line 76](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L76) · theorem

```text
∏ x : D, PositiveProduct.nonnegative x → RealRoot.sqrt (RealRing.mul x x) = x
```

### RealRoot.product_nonnegative

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L92) · definition

```text
∏ {x y : D},
PositiveProduct.nonnegative x
→ PositiveProduct.nonnegative y → PositiveProduct.nonnegative (RealRing.mul x y)
```

### RealRoot.multiplicative

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L94) · theorem

```text
∏ x y : D,
PositiveProduct.nonnegative x
→ PositiveProduct.nonnegative y
  → RealRoot.sqrt (RealRing.mul x y) =
    RealRing.mul (RealRoot.sqrt x) (RealRoot.sqrt y)
```

## Notation in context

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L8) · `Local Notation R := RationalScale.ring.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L9) · `Local Notation D := Dedekind.Real.Real.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L10) · `Local Notation L := Dedekind.Real.lower.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L11) · `Local Notation U := Dedekind.upper.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L12) · `Local Notation O := Ground.zero.`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L13) · `Local Notation I := Ground.one.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L14) · `Local Notation down := Dedekind.Real.down.`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L15) · `Local Notation round := Dedekind.Real.round.`

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L16) · `Local Notation incl := Dedekind.rational.`

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L18) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L19) · `Local Notation M := RealRing.mul.`
