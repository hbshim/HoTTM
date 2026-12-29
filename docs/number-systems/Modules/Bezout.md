# Bezout

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Bezout.
```

## Definitions and results

### SignedBezout.backward

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L12) · definition

```text
∏ (c : ℤ) (u : Integer),
graph c u
→ ∏ (a : ℤ) (v : Integer), graph a v → divides integer_ring u v → divides ring c a
```

### SignedBezout.common

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L18) · definition

```text
∏ (g : Integer) (a : ℤ),
divides integer_ring g (value a) → divides ring (normalize g) a
```

### SignedBezout.pullback

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L24) · definition

```text
∏ a b : ℤ, BezoutGCD integer_ring (value a) (value b) → BezoutGCD ring a b
```

### SignedBezout.bezout

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L47) · definition

```text
∏ a b : ℤ, BezoutGCD ring a b
```

### SignedBezout.forward

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L52) · definition

```text
∏ c a : ℤ, divides ring c a → divides integer_ring (value c) (value a)
```

### SignedBezout.greatest

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v#L56) · definition

```text
∏ a b c : ℤ,
divides ring c a
→ divides ring c b → divides ring c (BezoutGCD.gcd (SignedBezout.bezout a b))
```
