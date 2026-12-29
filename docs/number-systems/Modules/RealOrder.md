# RealOrder

[The ordered field of cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v)

```text
Require Import HoTTM.Mathematics.Analysis.RealOrder.
```

## Definitions and results

### RealOrder.cone

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L14) · definition

```text
PositiveCone RealRing.ring
```

### RealOrder.sign

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L24) · definition

```text
∏ x : D, Order.sign RealOrder.cone x
```

### RealOrder.linear

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L31) · definition

```text
LinearOrderStructure RealOrder.cone
```

### RealOrder.strict

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L32) · theorem

```text
∏ x y : D, Order.lt RealOrder.cone x y = Dedekind.lt x y
```

### RealOrder.lower_inclusion

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L49) · theorem

```text
∏ x y : D, (Dedekind.lt y x → 0) → Dedekind.le x y
```

### RealOrder.weak

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L61) · theorem

```text
∏ x y : D, Order.le RealOrder.cone x y = Dedekind.le x y
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L9) · `Local Notation O := Ground.zero.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L11) · `Local Notation pos := PositiveProduct.positive.`
