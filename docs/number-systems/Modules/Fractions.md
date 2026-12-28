# Fractions

[Rationals and extension of scalars](../Rationals.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Fractions.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Fractions.
```

## Definitions and results

### SignedLaws.comm

[Line 10](../../../Mathematics/Arithmetic/Fractions.v#L10) · definition

```text
∏ x y : ℤ, x * y = y * x
```

### SignedLaws.assoc

[Line 11](../../../Mathematics/Arithmetic/Fractions.v#L11) · definition

```text
∏ x y z : ℤ, x * y * z = x * (y * z)
```

### SignedLaws.swap

[Line 12](../../../Mathematics/Arithmetic/Fractions.v#L12) · definition

```text
∏ x y z : ℤ, x * (y * z) = y * (x * z)
```

### SignedLaws.one

[Line 14](../../../Mathematics/Arithmetic/Fractions.v#L14) · definition

```text
∏ x : ℤ, x * 1 = x
```

### SignedLaws.left_one

[Line 15](../../../Mathematics/Arithmetic/Fractions.v#L15) · definition

```text
∏ x : ℤ, 1 * x = x
```

### SignedLaws.add_comm

[Line 16](../../../Mathematics/Arithmetic/Fractions.v#L16) · definition

```text
∏ x y : ℤ, x + y = y + x
```

### SignedLaws.add_assoc

[Line 17](../../../Mathematics/Arithmetic/Fractions.v#L17) · definition

```text
∏ x y z : ℤ, x + y + z = x + (y + z)
```

### SignedLaws.add_swap

[Line 18](../../../Mathematics/Arithmetic/Fractions.v#L18) · definition

```text
∏ x y z : ℤ, x + (y + z) = y + (x + z)
```

### SignedLaws.distrib

[Line 20](../../../Mathematics/Arithmetic/Fractions.v#L20) · definition

```text
∏ x y z : ℤ, x * (y + z) = x * y + x * z
```

### SignedLaws.distrib_right

[Line 21](../../../Mathematics/Arithmetic/Fractions.v#L21) · definition

```text
∏ x y z : ℤ, (x + y) * z = x * z + y * z
```

### SignedLaws.neg_mul

[Line 23](../../../Mathematics/Arithmetic/Fractions.v#L23) · definition

```text
∏ x y : ℤ, - x * y = - (x * y)
```

### SignedLaws.neg_neg

[Line 29](../../../Mathematics/Arithmetic/Fractions.v#L29) · definition

```text
∏ x : ℤ, - - x = x
```

### Fractions.integral

[Line 66](../../../Mathematics/Arithmetic/Fractions.v#L66) · definition

```text
ℤ → Fraction
```

### Fractions.add

[Line 67](../../../Mathematics/Arithmetic/Fractions.v#L67) · definition

```text
Fraction → Fraction → Fraction
```

### Fractions.mul

[Line 70](../../../Mathematics/Arithmetic/Fractions.v#L70) · definition

```text
Fraction → Fraction → Fraction
```

### Fractions.neg

[Line 73](../../../Mathematics/Arithmetic/Fractions.v#L73) · definition

```text
Fraction → Fraction
```

### Fractions.same

[Line 75](../../../Mathematics/Arithmetic/Fractions.v#L75) · definition

```text
Fraction → Fraction → Type
```

### Fractions.same_prop

[Line 76](../../../Mathematics/Arithmetic/Fractions.v#L76) · definition

```text
Fraction → Fraction → HProp
```

### Fractions.trans

[Line 78](../../../Mathematics/Arithmetic/Fractions.v#L78) · definition

```text
∏ a b c : Fraction, Fractions.same a b → Fractions.same b c → Fractions.same a c
```

### Fractions.laws

[Line 86](../../../Mathematics/Arithmetic/Fractions.v#L86) · definition

```text
EquivalenceRelation.relation_pred Fractions.same
```

### Fractions.add_commutes

[Line 88](../../../Mathematics/Arithmetic/Fractions.v#L88) · definition

```text
∏ a b : Fraction, Fractions.same (Fractions.add a b) (Fractions.add b a)
```

### Fractions.mul_commutes

[Line 90](../../../Mathematics/Arithmetic/Fractions.v#L90) · definition

```text
∏ a b : Fraction, Fractions.same (Fractions.mul a b) (Fractions.mul b a)
```

### Fractions.add_respects

[Line 92](../../../Mathematics/Arithmetic/Fractions.v#L92) · definition

```text
∏ a b : Fraction,
Fractions.same a b
→ ∏ c : Fraction, Fractions.same (Fractions.add a c) (Fractions.add b c)
```

### Fractions.mul_respects

[Line 98](../../../Mathematics/Arithmetic/Fractions.v#L98) · definition

```text
∏ a b : Fraction,
Fractions.same a b
→ ∏ c : Fraction, Fractions.same (Fractions.mul a c) (Fractions.mul b c)
```

### Fractions.neg_respects

[Line 103](../../../Mathematics/Arithmetic/Fractions.v#L103) · definition

```text
∏ a b : Fraction,
Fractions.same a b → Fractions.same (Fractions.neg a) (Fractions.neg b)
```

## Structures and generated fields

### Fraction.Fraction

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · inductive

```text
Type
```

### Fraction.Build_Fraction

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · constructor

```text
ℤ → ∏ denominator : ℤ, IntegerOrder.positive denominator → Fraction
```

### Fraction.Fraction_rect

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ P : Fraction → Type,
(∏ (numerator denominator : ℤ) (positive : IntegerOrder.positive denominator),
 P
   {|
     Fraction.numerator := numerator;
     Fraction.denominator := denominator;
     Fraction.positive := positive
   |})
→ ∏ f0 : Fraction, P f0
```

### Fraction.Fraction_ind

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ P : Fraction → Prop,
(∏ (numerator denominator : ℤ) (positive : IntegerOrder.positive denominator),
 P
   {|
     Fraction.numerator := numerator;
     Fraction.denominator := denominator;
     Fraction.positive := positive
   |})
→ ∏ f0 : Fraction, P f0
```

### Fraction.Fraction_rec

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ P : Fraction → Set,
(∏ (numerator denominator : ℤ) (positive : IntegerOrder.positive denominator),
 P
   {|
     Fraction.numerator := numerator;
     Fraction.denominator := denominator;
     Fraction.positive := positive
   |})
→ ∏ f0 : Fraction, P f0
```

### Fraction.Fraction_sind

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ P : Fraction → SProp,
(∏ (numerator denominator : ℤ) (positive : IntegerOrder.positive denominator),
 P
   {|
     Fraction.numerator := numerator;
     Fraction.denominator := denominator;
     Fraction.positive := positive
   |})
→ ∏ f0 : Fraction, P f0
```

### Fraction.numerator

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
Fraction → ℤ
```

### Fraction.denominator

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
Fraction → ℤ
```

### Fraction.positive

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ f : Fraction, IntegerOrder.positive (Fraction.denominator f)
```

### Fraction.numerator_pred

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
ℤ → Type
```

### Fraction.denominator_pred

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
ℤ → Type
```

### Fraction.pred

[Line 56](../../../Mathematics/Arithmetic/Fractions.v#L56) · definition

```text
∏ denominator : ℤ, IntegerOrder.positive denominator → Type
```

## Notation in context

[Line 63](../../../Mathematics/Arithmetic/Fractions.v#L63) · `Local Notation n := Fraction.numerator.`

[Line 64](../../../Mathematics/Arithmetic/Fractions.v#L64) · `Local Notation d := Fraction.denominator.`
