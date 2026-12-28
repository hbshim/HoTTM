# SquareRoot

[Taking a nonnegative square root](../Roots.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/SquareRoot.v)

```text
Require Import HoTTM.Mathematics.Analysis.SquareRoot.
```

## Definitions and results

### RealRoot.lower

[Line 20](../../../Mathematics/Analysis/SquareRoot.v#L20) · definition

```text
D → Q → HProp
```

### RealRoot.intro

[Line 22](../../../Mathematics/Analysis/SquareRoot.v#L22) · definition

```text
∏ (x : D) {q a : Q}, q < a → O < a → L x (a * a) → RealRoot.lower x q
```

### RealRoot.sqrt

[Line 24](../../../Mathematics/Analysis/SquareRoot.v#L24) · definition

```text
D → D
```

### RealRoot.nonnegative

[Line 43](../../../Mathematics/Analysis/SquareRoot.v#L43) · definition

```text
∏ x : D, PositiveProduct.nonnegative (RealRoot.sqrt x)
```

### RealRoot.square_lower

[Line 44](../../../Mathematics/Analysis/SquareRoot.v#L44) · definition

```text
∏ (x : D) {q : Q}, O < q → L (RealRoot.sqrt x) q → L x (q * q)
```

### RealRoot.lower_square

[Line 50](../../../Mathematics/Analysis/SquareRoot.v#L50) · definition

```text
∏ (x : D) {q : Q}, O < q → L x (q * q) → L (RealRoot.sqrt x) q
```

### RealRoot.square

[Line 57](../../../Mathematics/Analysis/SquareRoot.v#L57) · theorem

```text
∏ x : D,
PositiveProduct.nonnegative x
→ RealRing.mul (RealRoot.sqrt x) (RealRoot.sqrt x) = x
```

### RealRoot.of_square

[Line 74](../../../Mathematics/Analysis/SquareRoot.v#L74) · theorem

```text
∏ x : D, PositiveProduct.nonnegative x → RealRoot.sqrt (RealRing.mul x x) = x
```

### RealRoot.product_nonnegative

[Line 90](../../../Mathematics/Analysis/SquareRoot.v#L90) · definition

```text
∏ {x y : D},
PositiveProduct.nonnegative x
→ PositiveProduct.nonnegative y → PositiveProduct.nonnegative (RealRing.mul x y)
```

### RealRoot.multiplicative

[Line 92](../../../Mathematics/Analysis/SquareRoot.v#L92) · theorem

```text
∏ x y : D,
PositiveProduct.nonnegative x
→ PositiveProduct.nonnegative y
  → RealRoot.sqrt (RealRing.mul x y) =
    RealRing.mul (RealRoot.sqrt x) (RealRoot.sqrt y)
```

## Notation in context

[Line 8](../../../Mathematics/Analysis/SquareRoot.v#L8) · `Local Notation R := RationalScale.ring.`

[Line 9](../../../Mathematics/Analysis/SquareRoot.v#L9) · `Local Notation D := Dedekind.Real.Real.`

[Line 10](../../../Mathematics/Analysis/SquareRoot.v#L10) · `Local Notation L := Dedekind.Real.lower.`

[Line 11](../../../Mathematics/Analysis/SquareRoot.v#L11) · `Local Notation U := Dedekind.upper.`

[Line 12](../../../Mathematics/Analysis/SquareRoot.v#L12) · `Local Notation O := Ground.zero.`

[Line 13](../../../Mathematics/Analysis/SquareRoot.v#L13) · `Local Notation I := Ground.one.`

[Line 14](../../../Mathematics/Analysis/SquareRoot.v#L14) · `Local Notation down := Dedekind.Real.down.`

[Line 15](../../../Mathematics/Analysis/SquareRoot.v#L15) · `Local Notation round := Dedekind.Real.round.`

[Line 16](../../../Mathematics/Analysis/SquareRoot.v#L16) · `Local Notation incl := Dedekind.rational.`

[Line 18](../../../Mathematics/Analysis/SquareRoot.v#L18) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 19](../../../Mathematics/Analysis/SquareRoot.v#L19) · `Local Notation M := RealRing.mul.`
