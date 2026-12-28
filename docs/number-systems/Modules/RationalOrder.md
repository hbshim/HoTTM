# RationalOrder

[Rationals and extension of scalars](../Rationals.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/RationalOrder.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.RationalOrder.
```

## Definitions and results

### RationalOrder.positive

[Line 11](../../../Mathematics/Arithmetic/RationalOrder.v#L11) · definition

```text
ℚ → HProp
```

### RationalOrder.intro

[Line 13](../../../Mathematics/Arithmetic/RationalOrder.v#L13) · definition

```text
∏ a : Fraction,
IntegerOrder.positive (Fraction.numerator a)
→ RationalOrder.positive (Rational.value a)
```

### RationalOrder.excludes_zero

[Line 16](../../../Mathematics/Arithmetic/RationalOrder.v#L16) · definition

```text
RationalOrder.positive Rational.zero → 0
```

### RationalOrder.sum

[Line 23](../../../Mathematics/Arithmetic/RationalOrder.v#L23) · definition

```text
∏ x y : ℚ,
RationalOrder.positive x
→ RationalOrder.positive y → RationalOrder.positive (x + y)
```

### RationalOrder.product

[Line 32](../../../Mathematics/Arithmetic/RationalOrder.v#L32) · definition

```text
∏ x y : ℚ,
RationalOrder.positive x
→ RationalOrder.positive y → RationalOrder.positive (x * y)
```

### RationalOrder.cone

[Line 40](../../../Mathematics/Arithmetic/RationalOrder.v#L40) · definition

```text
PositiveCone Rational.ring
```

### RationalOrder.nonzero

[Line 44](../../../Mathematics/Arithmetic/RationalOrder.v#L44) · definition

```text
∏ x : ℚ, RationalOrder.positive x → x = Rational.zero → 0
```

### RationalOrder.incompatible

[Line 46](../../../Mathematics/Arithmetic/RationalOrder.v#L46) · definition

```text
∏ x : ℚ, RationalOrder.positive x → RationalOrder.positive (- x) → 0
```

### RationalOrder.negative_nonzero

[Line 48](../../../Mathematics/Arithmetic/RationalOrder.v#L48) · definition

```text
∏ x : ℚ, RationalOrder.positive (- x) → x = Rational.zero → 0
```

### RationalOrder.sign_prop

[Line 52](../../../Mathematics/Arithmetic/RationalOrder.v#L52) · definition

```text
∏ x : ℚ, is_prop (Order.sign RationalOrder.cone x)
```

### RationalOrder.sign

[Line 65](../../../Mathematics/Arithmetic/RationalOrder.v#L65) · definition

```text
∏ x : ℚ, Order.sign RationalOrder.cone x
```

### RationalOrder.linear

[Line 73](../../../Mathematics/Arithmetic/RationalOrder.v#L73) · definition

```text
LinearOrderStructure RationalOrder.cone
```

### RationalOrder.lt

[Line 74](../../../Mathematics/Arithmetic/RationalOrder.v#L74) · definition

```text
ℚ → ℚ → HProp
```

### RationalOrder.le

[Line 75](../../../Mathematics/Arithmetic/RationalOrder.v#L75) · definition

```text
ℚ → ℚ → HProp
```

### RationalOrder.compare

[Line 76](../../../Mathematics/Arithmetic/RationalOrder.v#L76) · definition

```text
∏ x y : ℚ, (x = y) + ((x < y)%Q + (y < x)%Q)
```

### RationalOrder.decide_eq

[Line 84](../../../Mathematics/Arithmetic/RationalOrder.v#L84) · definition

```text
∏ x y : ℚ, decidable (x = y)
```

## Notation in context

[Line 7](../../../Mathematics/Arithmetic/RationalOrder.v#L7) · `Local Notation n := Fraction.numerator.`

[Line 8](../../../Mathematics/Arithmetic/RationalOrder.v#L8) · `Local Notation d := Fraction.denominator.`

[Line 9](../../../Mathematics/Arithmetic/RationalOrder.v#L9) · `Local Notation pos := IntegerOrder.positive.`

[Line 95](../../../Mathematics/Arithmetic/RationalOrder.v#L95) · `Infix "<" := RationalOrder.lt : rational_scope.`

[Line 96](../../../Mathematics/Arithmetic/RationalOrder.v#L96) · `Infix "≤" := RationalOrder.le : rational_scope.`
