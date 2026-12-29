# RationalExtension

[Rationals and extension of scalars](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.RationalExtension.
```

## Definitions and results

### RationalExtension.evaluate

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L20) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R),
(∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a)) → Fraction → R
```

### RationalExtension.clear_denominator

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L21) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a : Fraction),
CommutativeRing.mul R ((f ∘ Fraction.denominator) a)
  (RationalExtension.evaluate f units a) =
(f ∘ Fraction.numerator) a
```

### RationalExtension.cancel

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L24) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R),
(∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
→ ∏ (a : Fraction) (x y : R),
  CommutativeRing.mul R ((f ∘ Fraction.denominator) a) x =
  CommutativeRing.mul R ((f ∘ Fraction.denominator) a) y → x = y
```

### RationalExtension.solves

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L31) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a : Fraction) (v : R),
CommutativeRing.mul R ((f ∘ Fraction.denominator) a) v = (f ∘ Fraction.numerator) a
→ RationalExtension.evaluate f units a = v
```

### RationalExtension.respects

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L33) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a b : Fraction),
Fractions.same a b
→ RationalExtension.evaluate f units a = RationalExtension.evaluate f units b
```

### RationalExtension.extend

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L41) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R),
(∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a)) → ℚ → R
```

### RationalExtension.extends

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L43) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(z : ℤ), RationalExtension.extend f units z = f z
```

### RationalExtension.multiply

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L47) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a b : Fraction),
RationalExtension.evaluate f units (Fractions.mul a b) =
CommutativeRing.mul R (RationalExtension.evaluate f units a)
  (RationalExtension.evaluate f units b)
```

### RationalExtension.cross

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L55) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a b : Fraction),
CommutativeRing.mul R
  (CommutativeRing.mul R ((f ∘ Fraction.denominator) a)
     ((f ∘ Fraction.denominator) b))
  (RationalExtension.evaluate f units a) =
f (Fraction.numerator a * Fraction.denominator b)%Z
```

### RationalExtension.add

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L60) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(a b : Fraction),
RationalExtension.evaluate f units (Fractions.add a b) =
CommutativeRing.add R (RationalExtension.evaluate f units a)
  (RationalExtension.evaluate f units b)
```

### RationalExtension.extend_add

[Line 69](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L69) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(x y : ℚ),
RationalExtension.extend f units (x + y) =
CommutativeRing.add R (RationalExtension.extend f units x)
  (RationalExtension.extend f units y)
```

### RationalExtension.extend_mul

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L72) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(x y : ℚ),
RationalExtension.extend f units (x * y) =
CommutativeRing.mul R (RationalExtension.extend f units x)
  (RationalExtension.extend f units y)
```

### RationalExtension.extend_zero

[Line 75](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L75) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a)),
RationalExtension.extend f units Rational.zero = CommutativeRing.zero R
```

### RationalExtension.extend_neg

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L77) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(x : ℚ),
RationalExtension.extend f units (- x) =
CommutativeRing.neg R (RationalExtension.extend f units x)
```

### RationalExtension.hom

[Line 83](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L83) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R),
(∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
→ RingHom Rational.ring R
```

### RationalExtension.fraction_identity

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L88) · definition

```text
∏ a : Fraction,
(Fraction.denominator a * Rational.value a)%Q = Fraction.numerator a
```

### RationalExtension.unique

[Line 97](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L97) · definition

```text
∏ {R : CommutativeRing} (f : RingHom SignedRing.ring R)
(units : ∏ a : Fraction, Divisibility.unit R ((f ∘ Fraction.denominator) a))
(g : RingHom Rational.ring R),
(∏ z : ℤ, g z = f z) → ∏ q : ℚ, RationalExtension.extend f units q = g q
```

### positive_integer_image

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L117) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (f : RingHom SignedRing.ring R)
(k : ℕ), PositiveCone.positive P (f (Nat.succ k))
```

### denominator_unit

[Line 132](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L132) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R
→ PositiveCone R
  → ∏ (f : RingHom SignedRing.ring R) (a : Fraction),
    Divisibility.unit R (f (Fraction.denominator a))
```

### rational_extension

[Line 143](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L143) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R
→ PositiveCone R → RingHom SignedRing.ring R → RingHom Rational.ring R
```

### rational_extension_unique

[Line 146](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L146) · definition

```text
∏ {R : CommutativeRing} (K : FieldStructure R) (P : PositiveCone R)
(f : RingHom SignedRing.ring R) (g : RingHom Rational.ring R),
(∏ z : ℤ, g z = f z) → rational_extension K P f = g
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L7) · `Local Notation n := Fraction.numerator.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L8) · `Local Notation d := Fraction.denominator.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L9) · `Local Notation plus := (CommutativeRing.add R).`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L10) · `Local Notation times := (CommutativeRing.mul R).`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L11) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L12) · `Local Notation one := (CommutativeRing.one R).`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L13) · `Local Notation assoc := (CommutativeRing.mul_assoc R).`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L14) · `Local Notation comm := (CommutativeRing.mul_comm R).`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L15) · `Local Notation right_one := (CommutativeRing.mul_one R).`

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L16) · `Local Notation N := (λ a ↦ f (n a)).`

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L17) · `Local Notation D := (λ a ↦ f (d a)).`

[Line 114](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v#L114) · `Local Notation pos := (PositiveCone.positive P).`
