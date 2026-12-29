# Rationals

[Rationals and extension of scalars](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Rationals.
```

## Definitions and results

### Rational.Rational

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L9) · definition

```text
Type
```

### Rational.value

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L12) · definition

```text
Fraction → ℚ
```

### Rational.ratio

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L13) · definition

```text
ℤ → ∏ y : ℤ, IntegerOrder.positive y → ℚ
```

### Rational.of_integer

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L15) · definition

```text
ℤ → ℚ
```

### Rational.zero

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L16) · definition

```text
ℚ
```

### Rational.one

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L17) · definition

```text
ℚ
```

### Rational.carrier_set

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L18) · definition

```text
is_set ℚ
```

### Rational.eq_fraction

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L20) · definition

```text
∏ a b : Fraction, Rational.value a = Rational.value b ↔ Fractions.same a b
```

### Rational.equal

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L22) · definition

```text
∏ {a b : Fraction}, Fractions.same a b → Rational.value a = Rational.value b
```

### Rational.injective

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L23) · definition

```text
∏ x y : ℤ, x = y → x = y
```

### Rational.add

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L26) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.mul

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L30) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.neg

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L34) · definition

```text
ℚ → ℚ
```

### Rational.sub

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L35) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.law1

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L37) · definition

```text
∏ f g : ℚ → ℚ,
(∏ a : Fraction, f (Rational.value a) = g (Rational.value a)) → ∏ x : ℚ, f x = g x
```

### Rational.law2

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L40) · definition

```text
∏ f g : ℚ → ℚ → ℚ,
(∏ a b : Fraction,
 f (Rational.value a) (Rational.value b) = g (Rational.value a) (Rational.value b))
→ ∏ x y : ℚ, f x y = g x y
```

### Rational.law3

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L43) · definition

```text
∏ f g : ℚ → ℚ → ℚ → ℚ,
(∏ a b c : Fraction,
 f (Rational.value a) (Rational.value b) (Rational.value c) =
 g (Rational.value a) (Rational.value b) (Rational.value c))
→ ∏ x y z : ℚ, f x y z = g x y z
```

### Rational.add_comm

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L52) · definition

```text
∏ x y : ℚ, (x + y)%Q = (y + x)%Q
```

### Rational.mul_comm

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L54) · definition

```text
∏ x y : ℚ, (x * y)%Q = (y * x)%Q
```

### Rational.add_assoc

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L56) · definition

```text
∏ x y z : ℚ, (x + y + z)%Q = (x + (y + z))%Q
```

### Rational.mul_assoc

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L58) · definition

```text
∏ x y z : ℚ, (x * y * z)%Q = (x * (y * z))%Q
```

### Rational.distrib

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L60) · definition

```text
∏ x y z : ℚ, (x * (y + z))%Q = (x * y + x * z)%Q
```

### Rational.add_zero

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L62) · definition

```text
∏ x : ℚ, (x + Rational.zero)%Q = x
```

### Rational.mul_one

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L64) · definition

```text
∏ x : ℚ, (x * Rational.one)%Q = x
```

### Rational.cancel_sum

[Line 66](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L66) · definition

```text
∏ z : ℤ, z + - z = 0
```

### Rational.add_neg

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L67) · definition

```text
∏ x : ℚ, (x + - x)%Q = Rational.zero
```

### Rational.ring

[Line 74](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L74) · definition

```text
CommutativeRing
```

### Rational.embedding

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L80) · definition

```text
RingHom SignedRing.ring Rational.ring
```

### Rational.numerator_zero

[Line 89](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L89) · definition

```text
∏ a : Fraction, Fraction.numerator a = 0 → Rational.value a = Rational.zero
```

### Rational.invert_fraction

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L92) · definition

```text
∏ a : Fraction,
(Rational.value a = Rational.zero → 0)
→ Divisibility.unit Rational.ring (Rational.value a)
```

### Rational.invert

[Line 105](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L105) · definition

```text
∏ x : ℚ, (x = Rational.zero → 0) → Divisibility.unit Rational.ring x
```

### Rational.field

[Line 108](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L108) · definition

```text
FieldStructure Rational.ring
```

### Rational.inverse

[Line 112](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L112) · definition

```text
∏ x : ℚ, (x = Rational.zero → 0) → Rational.ring
```

### Rational.divide

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L113) · definition

```text
ℚ → ∏ y : ℚ, (y = Rational.zero → 0) → ℚ
```

## Notation in context

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L10) · `Notation "'ℚ'" := Rational : type_scope.`

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L119) · `Infix "+" := add : rational_scope.`

[Line 120](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L120) · `Infix "-" := sub : rational_scope.`

[Line 121](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L121) · `Notation "- x" := (neg x) : rational_scope.`

[Line 122](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L122) · `Infix "*" := mul : rational_scope.`

[Line 123](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Rationals.v#L123) · `Notation "x // y" := (ratio x%Z y%Z One.pt) (at level 40, left associativity) : rational_scope.`
