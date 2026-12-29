# RationalIntervals

[Certified bisection of the interval from 1 to 2](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.RationalIntervals.
```

## Definitions and results

### RationalInterval.halves

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L7) · definition

```text
(1 // 2 + 1 // 2)%Q = Rational.one
```

### RationalInterval.reflexive

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L10) · definition

```text
∏ x : ℚ, (x ≤ x)%Q
```

### RationalInterval.trans

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L11) · definition

```text
∏ {x y z : ℚ}, (x < y)%Q → (y < z)%Q → (x < z)%Q
```

### RationalInterval.weak

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L13) · definition

```text
∏ {x y : ℚ}, (x < y)%Q → (x ≤ y)%Q
```

### RationalInterval.mixed

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L14) · definition

```text
∏ {x y z : ℚ}, (x ≤ y)%Q → (y < z)%Q → (x < z)%Q
```

### RationalInterval.mixed_right

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L16) · definition

```text
∏ {x y z : ℚ}, (x < y)%Q → (y ≤ z)%Q → (x < z)%Q
```

### RationalInterval.le_trans

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L18) · definition

```text
∏ {x y z : ℚ}, (x ≤ y)%Q → (y ≤ z)%Q → (x ≤ z)%Q
```

### RationalInterval.antisym

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L20) · definition

```text
∏ {x y : ℚ}, (x ≤ y)%Q → (y ≤ x)%Q → x = y
```

### RationalInterval.translate

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L22) · definition

```text
∏ (t : ℚ) {x y : ℚ}, (x < y)%Q → (t + x < t + y)%Q
```

### RationalInterval.shift

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L24) · definition

```text
∏ (t : ℚ) {x y : ℚ}, (x < y)%Q → (x + t < y + t)%Q
```

### RationalInterval.gap

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L28) · definition

```text
ℚ → ℚ → ℚ
```

### RationalInterval.close

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L29) · definition

```text
∏ x y : ℚ, (x + RationalInterval.gap x y)%Q = y
```

### RationalInterval.extend

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L31) · definition

```text
∏ x t : ℚ, RationalOrder.positive t → (x < x + t)%Q
```

### RationalInterval.before

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L34) · definition

```text
∏ x t : ℚ, RationalOrder.positive t → (RationalInterval.gap t x < x)%Q
```

### RationalInterval.below

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L37) · definition

```text
ℚ → ℚ
```

### RationalInterval.above

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L38) · definition

```text
ℚ → ℚ
```

### RationalInterval.below_lt

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L39) · definition

```text
∏ x : ℚ, (RationalInterval.below x < x)%Q
```

### RationalInterval.lt_above

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L40) · definition

```text
∏ x : ℚ, (x < RationalInterval.above x)%Q
```

### RationalInterval.half

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L41) · definition

```text
ℚ → ℚ
```

### RationalInterval.half_positive

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L42) · definition

```text
∏ x : ℚ,
RationalOrder.positive x → RationalOrder.positive (RationalInterval.half x)
```

### RationalInterval.twice

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L44) · definition

```text
∏ x : ℚ, (RationalInterval.half x + RationalInterval.half x)%Q = x
```

### RationalInterval.midpoint

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L49) · definition

```text
ℚ → ℚ → ℚ
```

### RationalInterval.midpoint_left

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L50) · definition

```text
∏ x y : ℚ, (x < y)%Q → (x < RationalInterval.midpoint x y)%Q
```

### RationalInterval.midpoint_right

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L52) · definition

```text
∏ x y : ℚ, (x < y)%Q → (RationalInterval.midpoint x y < y)%Q
```

### RationalInterval.decide_lt

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalIntervals.v#L59) · definition

```text
∏ x y : ℚ, (x < y)%Q + (y ≤ x)%Q
```
