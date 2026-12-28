# Rationals

[Rationals and extension of scalars](../Rationals.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Rationals.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Rationals.
```

## Definitions and results

### Rational.Rational

[Line 9](../../../Mathematics/Arithmetic/Rationals.v#L9) · definition

```text
Type
```

### Rational.value

[Line 12](../../../Mathematics/Arithmetic/Rationals.v#L12) · definition

```text
Fraction → ℚ
```

### Rational.ratio

[Line 13](../../../Mathematics/Arithmetic/Rationals.v#L13) · definition

```text
ℤ → ∏ y : ℤ, IntegerOrder.positive y → ℚ
```

### Rational.of_integer

[Line 15](../../../Mathematics/Arithmetic/Rationals.v#L15) · definition

```text
ℤ → ℚ
```

### Rational.zero

[Line 16](../../../Mathematics/Arithmetic/Rationals.v#L16) · definition

```text
ℚ
```

### Rational.one

[Line 17](../../../Mathematics/Arithmetic/Rationals.v#L17) · definition

```text
ℚ
```

### Rational.carrier_set

[Line 18](../../../Mathematics/Arithmetic/Rationals.v#L18) · definition

```text
is_set ℚ
```

### Rational.eq_fraction

[Line 19](../../../Mathematics/Arithmetic/Rationals.v#L19) · definition

```text
∏ a b : Fraction, Rational.value a = Rational.value b ↔ Fractions.same a b
```

### Rational.equal

[Line 21](../../../Mathematics/Arithmetic/Rationals.v#L21) · definition

```text
∏ {a b : Fraction}, Fractions.same a b → Rational.value a = Rational.value b
```

### Rational.injective

[Line 22](../../../Mathematics/Arithmetic/Rationals.v#L22) · definition

```text
∏ x y : ℤ, x = y → x = y
```

### Rational.add

[Line 25](../../../Mathematics/Arithmetic/Rationals.v#L25) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.mul

[Line 29](../../../Mathematics/Arithmetic/Rationals.v#L29) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.neg

[Line 33](../../../Mathematics/Arithmetic/Rationals.v#L33) · definition

```text
ℚ → ℚ
```

### Rational.sub

[Line 34](../../../Mathematics/Arithmetic/Rationals.v#L34) · definition

```text
ℚ → ℚ → ℚ
```

### Rational.law1

[Line 36](../../../Mathematics/Arithmetic/Rationals.v#L36) · definition

```text
∏ f g : ℚ → ℚ,
(∏ a : Fraction, f (Rational.value a) = g (Rational.value a)) → ∏ x : ℚ, f x = g x
```

### Rational.law2

[Line 39](../../../Mathematics/Arithmetic/Rationals.v#L39) · definition

```text
∏ f g : ℚ → ℚ → ℚ,
(∏ a b : Fraction,
 f (Rational.value a) (Rational.value b) = g (Rational.value a) (Rational.value b))
→ ∏ x y : ℚ, f x y = g x y
```

### Rational.law3

[Line 42](../../../Mathematics/Arithmetic/Rationals.v#L42) · definition

```text
∏ f g : ℚ → ℚ → ℚ → ℚ,
(∏ a b c : Fraction,
 f (Rational.value a) (Rational.value b) (Rational.value c) =
 g (Rational.value a) (Rational.value b) (Rational.value c))
→ ∏ x y z : ℚ, f x y z = g x y z
```

### Rational.add_comm

[Line 51](../../../Mathematics/Arithmetic/Rationals.v#L51) · definition

```text
∏ x y : ℚ, (x + y)%Q = (y + x)%Q
```

### Rational.mul_comm

[Line 53](../../../Mathematics/Arithmetic/Rationals.v#L53) · definition

```text
∏ x y : ℚ, (x * y)%Q = (y * x)%Q
```

### Rational.add_assoc

[Line 55](../../../Mathematics/Arithmetic/Rationals.v#L55) · definition

```text
∏ x y z : ℚ, (x + y + z)%Q = (x + (y + z))%Q
```

### Rational.mul_assoc

[Line 57](../../../Mathematics/Arithmetic/Rationals.v#L57) · definition

```text
∏ x y z : ℚ, (x * y * z)%Q = (x * (y * z))%Q
```

### Rational.distrib

[Line 59](../../../Mathematics/Arithmetic/Rationals.v#L59) · definition

```text
∏ x y z : ℚ, (x * (y + z))%Q = (x * y + x * z)%Q
```

### Rational.add_zero

[Line 61](../../../Mathematics/Arithmetic/Rationals.v#L61) · definition

```text
∏ x : ℚ, (x + Rational.zero)%Q = x
```

### Rational.mul_one

[Line 63](../../../Mathematics/Arithmetic/Rationals.v#L63) · definition

```text
∏ x : ℚ, (x * Rational.one)%Q = x
```

### Rational.cancel_sum

[Line 65](../../../Mathematics/Arithmetic/Rationals.v#L65) · definition

```text
∏ z : ℤ, z + - z = 0
```

### Rational.add_neg

[Line 66](../../../Mathematics/Arithmetic/Rationals.v#L66) · definition

```text
∏ x : ℚ, (x + - x)%Q = Rational.zero
```

### Rational.ring

[Line 73](../../../Mathematics/Arithmetic/Rationals.v#L73) · definition

```text
CommutativeRing
```

### Rational.embedding

[Line 79](../../../Mathematics/Arithmetic/Rationals.v#L79) · definition

```text
RingHom SignedRing.ring Rational.ring
```

### Rational.numerator_zero

[Line 88](../../../Mathematics/Arithmetic/Rationals.v#L88) · definition

```text
∏ a : Fraction, Fraction.numerator a = 0 → Rational.value a = Rational.zero
```

### Rational.invert_fraction

[Line 91](../../../Mathematics/Arithmetic/Rationals.v#L91) · definition

```text
∏ a : Fraction,
(Rational.value a = Rational.zero → 0)
→ Divisibility.unit Rational.ring (Rational.value a)
```

### Rational.invert

[Line 104](../../../Mathematics/Arithmetic/Rationals.v#L104) · definition

```text
∏ x : ℚ, (x = Rational.zero → 0) → Divisibility.unit Rational.ring x
```

### Rational.field

[Line 107](../../../Mathematics/Arithmetic/Rationals.v#L107) · definition

```text
FieldStructure Rational.ring
```

### Rational.inverse

[Line 110](../../../Mathematics/Arithmetic/Rationals.v#L110) · definition

```text
∏ x : ℚ, (x = Rational.zero → 0) → Rational.ring
```

### Rational.divide

[Line 111](../../../Mathematics/Arithmetic/Rationals.v#L111) · definition

```text
ℚ → ∏ y : ℚ, (y = Rational.zero → 0) → ℚ
```

## Notation in context

[Line 10](../../../Mathematics/Arithmetic/Rationals.v#L10) · `Notation "'ℚ'" := Rational : type_scope.`

[Line 117](../../../Mathematics/Arithmetic/Rationals.v#L117) · `Infix "+" := add : rational_scope.`

[Line 118](../../../Mathematics/Arithmetic/Rationals.v#L118) · `Infix "-" := sub : rational_scope.`

[Line 119](../../../Mathematics/Arithmetic/Rationals.v#L119) · `Notation "- x" := (neg x) : rational_scope.`

[Line 120](../../../Mathematics/Arithmetic/Rationals.v#L120) · `Infix "*" := mul : rational_scope.`

[Line 121](../../../Mathematics/Arithmetic/Rationals.v#L121) · `Notation "x // y" := (ratio x%Z y%Z One.pt) (at level 40, left associativity) : rational_scope.`
