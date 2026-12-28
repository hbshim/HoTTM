# Bezout

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Bezout.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Bezout.
```

## Definitions and results

### SignedBezout.backward

[Line 12](../../../Mathematics/Arithmetic/Bezout.v#L12) · definition

```text
∏ (c : ℤ) (u : Integer),
graph c u
→ ∏ (a : ℤ) (v : Integer), graph a v → divides integer_ring u v → divides ring c a
```

### SignedBezout.common

[Line 18](../../../Mathematics/Arithmetic/Bezout.v#L18) · definition

```text
∏ (g : Integer) (a : ℤ),
divides integer_ring g (value a) → divides ring (normalize g) a
```

### SignedBezout.pullback

[Line 24](../../../Mathematics/Arithmetic/Bezout.v#L24) · definition

```text
∏ a b : ℤ, BezoutGCD integer_ring (value a) (value b) → BezoutGCD ring a b
```

### SignedBezout.bezout

[Line 46](../../../Mathematics/Arithmetic/Bezout.v#L46) · definition

```text
∏ a b : ℤ, BezoutGCD ring a b
```

### SignedBezout.forward

[Line 51](../../../Mathematics/Arithmetic/Bezout.v#L51) · definition

```text
∏ c a : ℤ, divides ring c a → divides integer_ring (value c) (value a)
```

### SignedBezout.greatest

[Line 55](../../../Mathematics/Arithmetic/Bezout.v#L55) · definition

```text
∏ a b c : ℤ,
divides ring c a
→ divides ring c b → divides ring c (BezoutGCD.gcd (SignedBezout.bezout a b))
```
