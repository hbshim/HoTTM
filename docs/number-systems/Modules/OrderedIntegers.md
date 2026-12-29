# OrderedIntegers

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.OrderedIntegers.
```

## Definitions and results

### IntegerOrder.positive

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L6) · definition

```text
ℤ → HProp
```

### IntegerOrder.sum

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L14) · definition

```text
∏ x y : ℤ,
IntegerOrder.positive x → IntegerOrder.positive y → IntegerOrder.positive (x + y)
```

### IntegerOrder.product

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L25) · definition

```text
∏ x y : ℤ,
IntegerOrder.positive x → IntegerOrder.positive y → IntegerOrder.positive (x * y)
```

### IntegerOrder.cone

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L38) · definition

```text
PositiveCone SignedRing.ring
```

### IntegerOrder.sign

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L42) · definition

```text
∏ x : ℤ, Order.sign IntegerOrder.cone x
```

### IntegerOrder.linear

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L49) · definition

```text
LinearOrderStructure IntegerOrder.cone
```

### IntegerOrder.lt

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L50) · definition

```text
ℤ → ℤ → HProp
```

### IntegerOrder.le

[Line 51](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L51) · definition

```text
ℤ → ℤ → HProp
```

### IntegerOrder.compare

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L52) · definition

```text
∏ x y : ℤ, ((x = y) + (IntegerOrder.lt x y + IntegerOrder.lt y x))%type
```

### IntegerOrder.nonzero

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/OrderedIntegers.v#L61) · definition

```text
∏ x : ℤ, IntegerOrder.positive x → x = 0 → 0
```
