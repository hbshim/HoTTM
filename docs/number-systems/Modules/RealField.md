# RealField

[The ordered field of cuts](../Field.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/RealField.v)

```text
Require Import HoTTM.Mathematics.Analysis.RealField.
```

## Definitions and results

### RealField.positive_inverse

[Line 15](../../../Mathematics/Analysis/RealField.v#L15) · definition

```text
∏ x : D, pos x → Divisibility.unit RealRing.ring x
```

### RealField.invert

[Line 20](../../../Mathematics/Analysis/RealField.v#L20) · definition

```text
∏ x : D, unequal x zero → Divisibility.unit RealRing.ring x
```

### RealField.nontrivial

[Line 28](../../../Mathematics/Analysis/RealField.v#L28) · definition

```text
unequal one zero
```

### RealField.field

[Line 30](../../../Mathematics/Analysis/RealField.v#L30) · definition

```text
FieldStructure RealRing.ring
```

### RealField.inverse

[Line 32](../../../Mathematics/Analysis/RealField.v#L32) · definition

```text
∏ x : D, unequal x zero → RealRing.ring
```

### RealField.inverse_law

[Line 33](../../../Mathematics/Analysis/RealField.v#L33) · definition

```text
∏ (x : D) (h : unequal x zero), RealRing.mul x (RealField.inverse x h) = one
```

## Notation in context

[Line 7](../../../Mathematics/Analysis/RealField.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](../../../Mathematics/Analysis/RealField.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](../../../Mathematics/Analysis/RealField.v#L9) · `Local Notation O := Ground.zero.`

[Line 10](../../../Mathematics/Analysis/RealField.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](../../../Mathematics/Analysis/RealField.v#L11) · `Local Notation pos := PositiveProduct.positive.`

[Line 14](../../../Mathematics/Analysis/RealField.v#L14) · `Local Notation R := RealRing.ring.`
