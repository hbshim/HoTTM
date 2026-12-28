# Reciprocal

[The ordered field of cuts](../Field.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Reciprocal.v)

```text
Require Import HoTTM.Mathematics.Analysis.Reciprocal.
```

## Definitions and results

### Reciprocal.lower

[Line 20](../../../Mathematics/Analysis/Reciprocal.v#L20) · definition

```text
D → Q → HProp
```

### Reciprocal.intro

[Line 21](../../../Mathematics/Analysis/Reciprocal.v#L21) · definition

```text
∏ (x : D) {b q : Q}, U x b → b * q < I → Reciprocal.lower x q
```

### Reciprocal.positive

[Line 23](../../../Mathematics/Analysis/Reciprocal.v#L23) · definition

```text
∏ x : D, Reciprocal.lower x O
```

### Reciprocal.reciprocal

[Line 28](../../../Mathematics/Analysis/Reciprocal.v#L28) · definition

```text
∏ x : D, PositiveProduct.positive x → D
```

### Reciprocal.diff

[Line 44](../../../Mathematics/Analysis/Reciprocal.v#L44) · definition

```text
∏ x s : Q, x * (- s + I) = - (x * s) + x
```

### Reciprocal.squeeze

[Line 47](../../../Mathematics/Analysis/Reciprocal.v#L47) · theorem

```text
∏ a b p s : Q, p < b → s < I → b < a + (- (p * s) + p) → b * s < a
```

### Reciprocal.product

[Line 61](../../../Mathematics/Analysis/Reciprocal.v#L61) · theorem

```text
∏ (x : D) (t : PositiveProduct.positive x),
PositiveProduct.mul x (Reciprocal.reciprocal x t) = one
```

## Notation in context

[Line 7](../../../Mathematics/Analysis/Reciprocal.v#L7) · `Local Notation R := RationalScale.ring.`

[Line 8](../../../Mathematics/Analysis/Reciprocal.v#L8) · `Local Notation D := Dedekind.Real.Real.`

[Line 9](../../../Mathematics/Analysis/Reciprocal.v#L9) · `Local Notation L := Dedekind.Real.lower.`

[Line 10](../../../Mathematics/Analysis/Reciprocal.v#L10) · `Local Notation U := Dedekind.upper.`

[Line 11](../../../Mathematics/Analysis/Reciprocal.v#L11) · `Local Notation O := Ground.zero.`

[Line 12](../../../Mathematics/Analysis/Reciprocal.v#L12) · `Local Notation I := Ground.one.`

[Line 13](../../../Mathematics/Analysis/Reciprocal.v#L13) · `Local Notation down := Dedekind.Real.down.`

[Line 14](../../../Mathematics/Analysis/Reciprocal.v#L14) · `Local Notation round := Dedekind.Real.round.`

[Line 15](../../../Mathematics/Analysis/Reciprocal.v#L15) · `Local Notation incl := Dedekind.rational.`

[Line 19](../../../Mathematics/Analysis/Reciprocal.v#L19) · `Local Notation pos := PositiveProduct.positive.`
