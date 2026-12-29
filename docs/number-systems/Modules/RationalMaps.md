# RationalMaps

[Rationals and extension of scalars](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.RationalMaps.
```

## Definitions and results

### rational_extension_extends

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L7) · definition

```text
∏ {R : CommutativeRing} (K : FieldStructure R) (P : PositiveCone R)
(f : RingHom SignedRing.ring R) (z : ℤ), rational_extension K P f z = f z
```

### preserves_strict_order

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L12) · definition

```text
∏ {A B : CommutativeRing} (P : PositiveCone A) (Q : PositiveCone B)
(g : RingHom A B),
(∏ x : A, PositiveCone.positive P x → PositiveCone.positive Q (g x))
→ ∏ x y : A, Order.lt P x y → Order.lt Q (g x) (g y)
```

### RationalMaps.reflect_multiple

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L29) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (x : R) (n : ℕ),
  PositiveCone.positive P
    (CommutativeRing.mul R (compose_hom g Rational.embedding (Nat.succ n)) x)
  → PositiveCone.positive P x
```

### RationalMaps.positive_integer

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L45) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (g : RingHom Rational.ring R)
(z : ℤ),
IntegerOrder.positive z
→ PositiveCone.positive P (compose_hom g Rational.embedding z)
```

### RationalMaps.reflect_denominator

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L52) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (d : ℤ),
  IntegerOrder.positive d
  → ∏ x : R,
    PositiveCone.positive P
      (CommutativeRing.mul R (compose_hom g Rational.embedding d) x)
    → PositiveCone.positive P x
```

### RationalMaps.positive

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L60) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (x : ℚ),
  RationalOrder.positive x → PositiveCone.positive P (g x)
```

### RationalMaps.preserves

[Line 69](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L69) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (x y : ℚ), (x < y)%Q → Order.lt P (g x) (g y)
```

### RationalMaps.reflects

[Line 71](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L71) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (x y : ℚ), Order.lt P (g x) (g y) → (x < y)%Q
```

### RationalMaps.injective

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L79) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ (g : RingHom Rational.ring R) (x y : ℚ), g x = g y → x = y
```

## Notation in context

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L24) · `Local Notation pos := (PositiveCone.positive P).`

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L25) · `Local Notation mul := (CommutativeRing.mul R).`

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L26) · `Local Notation add := (CommutativeRing.add R).`

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v#L27) · `Local Notation integer := (compose_hom g Rational.embedding).`
