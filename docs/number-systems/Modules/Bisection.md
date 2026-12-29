# Bisection

[Certified bisection of the interval from 1 to 2](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Bisection.
```

## Definitions and results

### Dyadic.next

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L13) · definition

```text
Fraction → Fraction
```

### Dyadic.left

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L15) · definition

```text
Fraction → Fraction
```

### Dyadic.right

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L18) · definition

```text
Fraction → Fraction
```

### Dyadic.step

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L19) · definition

```text
Fraction → Fraction
```

### Dyadic.same_left

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L27) · definition

```text
∏ a : Fraction, Rational.value (Dyadic.left a) = Rational.value a
```

### Dyadic.same_right

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L29) · definition

```text
∏ a : Fraction,
Rational.value (Dyadic.next (Dyadic.right a)) = Rational.value (Dyadic.next a)
```

### Dyadic.advance

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L31) · definition

```text
∏ a : Fraction,
(Rational.value a + Rational.value (Dyadic.step a))%Q =
Rational.value (Dyadic.next a)
```

### Dyadic.half

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L34) · definition

```text
∏ a : Fraction,
Rational.value (Dyadic.step (Dyadic.left a)) =
(1 // 2 * Rational.value (Dyadic.step a))%Q
```

### SqrtTwo.two

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L45) · definition

```text
ℚ
```

### SqrtTwo.square

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L46) · definition

```text
ℚ → ℚ
```

### SqrtTwo.lower_at

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L47) · definition

```text
Fraction → ℚ
```

### SqrtTwo.upper_at

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L48) · definition

```text
Fraction → ℚ
```

### SqrtTwo.middle

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L49) · definition

```text
Fraction → ℚ
```

### SqrtTwo.width

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L50) · definition

```text
Fraction → ℚ
```

### SqrtTwo.choose

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L52) · definition

```text
∏ a : Fraction,
(SqrtTwo.square (SqrtTwo.middle a) ≤ SqrtTwo.two)%Q +
(SqrtTwo.two ≤ SqrtTwo.square (SqrtTwo.middle a))%Q
```

### SqrtTwo.bisect

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L59) · definition

```text
Fraction → Fraction
```

### SqrtTwo.start

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L61) · definition

```text
Fraction
```

### SqrtTwo.state

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L62) · definition

```text
ℕ → Fraction
```

### SqrtTwo.lower

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L63) · definition

```text
ℕ → ℚ
```

### SqrtTwo.upper

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L64) · definition

```text
ℕ → ℚ
```

### SqrtTwo.error

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L65) · definition

```text
ℕ → ℚ
```

### SqrtTwo.width_positive

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L67) · definition

```text
∏ a : Fraction, RationalOrder.positive (SqrtTwo.width a)
```

### SqrtTwo.ordered

[Line 69](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L69) · definition

```text
∏ a : Fraction, (SqrtTwo.lower_at a < SqrtTwo.upper_at a)%Q
```

### SqrtTwo.left_order

[Line 76](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L76) · definition

```text
∏ a : Fraction, (SqrtTwo.lower_at a < SqrtTwo.middle a)%Q
```

### SqrtTwo.right_order

[Line 78](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L78) · definition

```text
∏ a : Fraction, (SqrtTwo.middle a < SqrtTwo.upper_at a)%Q
```

### SqrtTwo.nesting

[Line 81](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L81) · definition

```text
∏ a : Fraction,
(SqrtTwo.lower_at a ≤ SqrtTwo.lower_at (SqrtTwo.bisect a))%Q
× (SqrtTwo.upper_at (SqrtTwo.bisect a) ≤ SqrtTwo.upper_at a)%Q
```

### SqrtTwo.halving

[Line 95](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L95) · definition

```text
∏ a : Fraction, SqrtTwo.width (SqrtTwo.bisect a) = (1 // 2 * SqrtTwo.width a)%Q
```

### SqrtTwo.width_error

[Line 97](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L97) · definition

```text
∏ k : ℕ, SqrtTwo.width (SqrtTwo.state k) = SqrtTwo.error k
```

### SqrtTwo.exact_error

[Line 102](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L102) · definition

```text
∏ k : ℕ, (SqrtTwo.upper k - SqrtTwo.lower k)%Q = SqrtTwo.error k
```

### SqrtTwo.straddles

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L107) · definition

```text
Fraction → Type
```

### SqrtTwo.preserve

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L109) · definition

```text
∏ a : Fraction, SqrtTwo.straddles a → SqrtTwo.straddles (SqrtTwo.bisect a)
```

### SqrtTwo.initial

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L117) · definition

```text
SqrtTwo.straddles SqrtTwo.start
```

### SqrtTwo.squares

[Line 125](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L125) · definition

```text
∏ k : ℕ, SqrtTwo.straddles (SqrtTwo.state k)
```

### SqrtTwo.nonnegative

[Line 127](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L127) · definition

```text
∏ k : ℕ, (Rational.zero ≤ SqrtTwo.lower k)%Q
```

### SqrtTwo.nested

[Line 134](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L134) · definition

```text
∏ k : ℕ,
(SqrtTwo.lower k ≤ SqrtTwo.lower (Nat.succ k))%Q
× (SqrtTwo.upper (Nat.succ k) ≤ SqrtTwo.upper k)%Q
```

### SqrtTwo.error_bound

[Line 136](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L136) · definition

```text
∏ k : ℕ, (SqrtTwo.upper k - SqrtTwo.lower k ≤ SqrtTwo.error k)%Q
```

## Notation in context

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L11) · `Local Notation n := Fraction.numerator.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v#L12) · `Local Notation d := Fraction.denominator.`
