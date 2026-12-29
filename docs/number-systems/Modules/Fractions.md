# Fractions

[Rationals and extension of scalars](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Fractions.
```

## Definitions and results

### SignedLaws.comm

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L10) · definition

```text
∏ x y : ℤ, x * y = y * x
```

### SignedLaws.assoc

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L11) · definition

```text
∏ x y z : ℤ, x * y * z = x * (y * z)
```

### SignedLaws.swap

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L12) · definition

```text
∏ x y z : ℤ, x * (y * z) = y * (x * z)
```

### SignedLaws.one

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L14) · definition

```text
∏ x : ℤ, x * 1 = x
```

### SignedLaws.left_one

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L15) · definition

```text
∏ x : ℤ, 1 * x = x
```

### SignedLaws.add_comm

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L16) · definition

```text
∏ x y : ℤ, x + y = y + x
```

### SignedLaws.add_assoc

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L17) · definition

```text
∏ x y z : ℤ, x + y + z = x + (y + z)
```

### SignedLaws.add_swap

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L18) · definition

```text
∏ x y z : ℤ, x + (y + z) = y + (x + z)
```

### SignedLaws.distrib

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L20) · definition

```text
∏ x y z : ℤ, x * (y + z) = x * y + x * z
```

### SignedLaws.distrib_right

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L21) · definition

```text
∏ x y z : ℤ, (x + y) * z = x * z + y * z
```

### SignedLaws.neg_mul

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L23) · definition

```text
∏ x y : ℤ, - x * y = - (x * y)
```

### SignedLaws.neg_neg

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L29) · definition

```text
∏ x : ℤ, - - x = x
```

### Fractions.integral

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L67) · definition

```text
ℤ → Fraction
```

### Fractions.add

[Line 68](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L68) · definition

```text
Fraction → Fraction → Fraction
```

### Fractions.mul

[Line 71](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L71) · definition

```text
Fraction → Fraction → Fraction
```

### Fractions.neg

[Line 74](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L74) · definition

```text
Fraction → Fraction
```

### Fractions.same

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L77) · definition

```text
Fraction → Fraction → Type
```

### Fractions.same_prop

[Line 78](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L78) · definition

```text
Fraction → Fraction → HProp
```

### Fractions.trans

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L80) · definition

```text
∏ a b c : Fraction, Fractions.same a b → Fractions.same b c → Fractions.same a c
```

### Fractions.laws

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L88) · definition

```text
EquivalenceRelation.relation_pred Fractions.same
```

### Fractions.add_commutes

[Line 90](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L90) · definition

```text
∏ a b : Fraction, Fractions.same (Fractions.add a b) (Fractions.add b a)
```

### Fractions.mul_commutes

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L92) · definition

```text
∏ a b : Fraction, Fractions.same (Fractions.mul a b) (Fractions.mul b a)
```

### Fractions.add_respects

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L94) · definition

```text
∏ a b : Fraction,
Fractions.same a b
→ ∏ c : Fraction, Fractions.same (Fractions.add a c) (Fractions.add b c)
```

### Fractions.mul_respects

[Line 100](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L100) · definition

```text
∏ a b : Fraction,
Fractions.same a b
→ ∏ c : Fraction, Fractions.same (Fractions.mul a c) (Fractions.mul b c)
```

### Fractions.neg_respects

[Line 105](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L105) · definition

```text
∏ a b : Fraction,
Fractions.same a b → Fractions.same (Fractions.neg a) (Fractions.neg b)
```

## Structures and generated fields

### Fraction.Fraction

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · inductive

```text
Type
```

### Fraction.Build_Fraction

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · constructor

```text
ℤ → ∏ denominator : ℤ, IntegerOrder.positive denominator → Fraction
```

### Fraction.Fraction_rect

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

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

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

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

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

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

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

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

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
Fraction → ℤ
```

### Fraction.denominator

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
Fraction → ℤ
```

### Fraction.positive

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
∏ f : Fraction, IntegerOrder.positive (Fraction.denominator f)
```

### Fraction.numerator_pred

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
ℤ → Type
```

### Fraction.denominator_pred

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
ℤ → Type
```

### Fraction.pred

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L57) · definition

```text
∏ denominator : ℤ, IntegerOrder.positive denominator → Type
```

## Notation in context

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L64) · `Local Notation n := Fraction.numerator.`

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Fractions.v#L65) · `Local Notation d := Fraction.denominator.`
