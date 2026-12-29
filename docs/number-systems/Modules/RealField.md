# RealField

[The ordered field of cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v)

```text
Require Import HoTTM.Mathematics.Analysis.RealField.
```

## Definitions and results

### RealField.positive_inverse

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L15) · definition

```text
∏ x : D, pos x → Divisibility.unit RealRing.ring x
```

### RealField.invert

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L20) · definition

```text
∏ x : D, unequal x zero → Divisibility.unit RealRing.ring x
```

### RealField.nontrivial

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L28) · definition

```text
unequal one zero
```

### RealField.field

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L30) · definition

```text
FieldStructure RealRing.ring
```

### RealField.inverse

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L32) · definition

```text
∏ x : D, unequal x zero → RealRing.ring
```

### RealField.inverse_law

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L33) · definition

```text
∏ (x : D) (h : unequal x zero), RealRing.mul x (RealField.inverse x h) = one
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L9) · `Local Notation O := Ground.zero.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L11) · `Local Notation pos := PositiveProduct.positive.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v#L14) · `Local Notation R := RealRing.ring.`
