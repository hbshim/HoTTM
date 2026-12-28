# NormLaws

[From squared norms to the triangle inequality](../Norms.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/NormLaws.v)

```text
Require Import HoTTM.Mathematics.Analysis.NormLaws.
```

## Definitions and results

### NormLaws.nonneg

[Line 13](../../../Mathematics/Analysis/NormLaws.v#L13) · definition

```text
∏ {x : D}, Squares.nonnegative P x → nn x
```

### NormLaws.square_nonnegative

[Line 15](../../../Mathematics/Analysis/NormLaws.v#L15) · definition

```text
∏ x : D, nn (M x x)
```

### NormLaws.transitive

[Line 16](../../../Mathematics/Analysis/NormLaws.v#L16) · definition

```text
∏ {x y z : D}, le x y → le y z → le x z
```

### NormLaws.plus_right

[Line 17](../../../Mathematics/Analysis/NormLaws.v#L17) · definition

```text
∏ x y : D, nn y → le x (add x y)
```

### NormLaws.monotone

[Line 22](../../../Mathematics/Analysis/NormLaws.v#L22) · definition

```text
∏ {x y : D}, le x y → le (sqrt x) (sqrt y)
```

### NormLaws.component

[Line 28](../../../Mathematics/Analysis/NormLaws.v#L28) · definition

```text
∏ x y : D, le (M x x) y → le x (sqrt y)
```

### NormLaws.expansion

[Line 37](../../../Mathematics/Analysis/NormLaws.v#L37) · definition

```text
∏ a b : D, M (add a b) (add a b) = add (add (M a a) (M b b)) (add (M a b) (M a b))
```

### NormLaws.triangle

[Line 45](../../../Mathematics/Analysis/NormLaws.v#L45) · theorem

```text
∏ x y d : D,
nn x
→ nn y
  → le d (sqrt (M x y))
    → le (sqrt (add (add x y) (add d d))) (add (sqrt x) (sqrt y))
```

### NormLaws.definite

[Line 57](../../../Mathematics/Analysis/NormLaws.v#L57) · definition

```text
∏ x : D, nn x → sqrt x = zero → x = zero
```

## Notation in context

[Line 5](../../../Mathematics/Analysis/NormLaws.v#L5) · `Local Notation D := Dedekind.Real.Real.`

[Line 6](../../../Mathematics/Analysis/NormLaws.v#L6) · `Local Notation R := RealRing.ring.`

[Line 7](../../../Mathematics/Analysis/NormLaws.v#L7) · `Local Notation P := RealOrder.cone.`

[Line 8](../../../Mathematics/Analysis/NormLaws.v#L8) · `Local Notation T := RealOrder.linear.`

[Line 9](../../../Mathematics/Analysis/NormLaws.v#L9) · `Local Notation M := RealRing.mul.`

[Line 10](../../../Mathematics/Analysis/NormLaws.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](../../../Mathematics/Analysis/NormLaws.v#L11) · `Local Notation le := Dedekind.le.`
