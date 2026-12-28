# FormalBezout

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/FormalBezout.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.FormalBezout.
```

## Definitions and results

### divides_sum

[Line 41](../../../Mathematics/Arithmetic/FormalBezout.v#L41) · definition

```text
∏ g x y : Integer, g ∣ x → g ∣ y → g ∣ x ⊕ y
```

### divides_multiple

[Line 46](../../../Mathematics/Arithmetic/FormalBezout.v#L46) · definition

```text
∏ g x t : Integer, g ∣ x → g ∣ x ⊗ t
```

### bezout_step

[Line 51](../../../Mathematics/Arithmetic/FormalBezout.v#L51) · definition

```text
∏ a b q r : Integer,
a = b ⊗ q ⊕ r → BezoutGCD integer_ring b r → BezoutGCD integer_ring a b
```

### integer_bezout

[Line 74](../../../Mathematics/Arithmetic/FormalBezout.v#L74) · definition

```text
∏ a b : Integer, BezoutGCD integer_ring a b
```

### gcd_greatest

[Line 95](../../../Mathematics/Arithmetic/FormalBezout.v#L95) · definition

```text
∏ (a b : Integer) (d : BezoutGCD integer_ring a b) (c : Integer),
c ∣ a → c ∣ b → c ∣ BezoutGCD.gcd d
```

### euclid_lemma

[Line 103](../../../Mathematics/Arithmetic/FormalBezout.v#L103) · definition

```text
∏ p : Integer,
irreducible integer_ring p → ∏ a b : Integer, p ∣ a ⊗ b → ((p ∣ a) + (p ∣ b))%type
```

### prime_of_irreducible

[Line 127](../../../Mathematics/Arithmetic/FormalBezout.v#L127) · definition

```text
∏ p : Integer, irreducible integer_ring p → prime integer_ring p
```

### irreducible_of_prime

[Line 130](../../../Mathematics/Arithmetic/FormalBezout.v#L130) · definition

```text
∏ p : Integer, prime integer_ring p → irreducible integer_ring p
```

### prime_iff_irreducible

[Line 143](../../../Mathematics/Arithmetic/FormalBezout.v#L143) · definition

```text
∏ p : Integer, prime integer_ring p ↔ irreducible integer_ring p
```

## Notation in context

[Line 2](../../../Mathematics/Arithmetic/FormalBezout.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/Arithmetic/FormalBezout.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 39](../../../Mathematics/Arithmetic/FormalBezout.v#L39) · `Local Notation "a ∣ b" := (divides integer_ring a b) (at level 70) : formal_difference_scope.`
