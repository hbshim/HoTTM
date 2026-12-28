# Divisibility

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Algebra/Divisibility.v)

```text
Require Import HoTTM.Mathematics.Algebra.Divisibility.
```

## Definitions and results

### divides

[Line 6](../../../Mathematics/Algebra/Divisibility.v#L6) · definition

```text
∏ R : CommutativeRing, R → R → Type
```

### unit

[Line 8](../../../Mathematics/Algebra/Divisibility.v#L8) · definition

```text
∏ R : CommutativeRing, R → Type
```

### associated

[Line 10](../../../Mathematics/Algebra/Divisibility.v#L10) · definition

```text
∏ R : CommutativeRing, R → R → Type
```

### irreducible

[Line 12](../../../Mathematics/Algebra/Divisibility.v#L12) · definition

```text
∏ R : CommutativeRing, R → Type
```

### prime

[Line 15](../../../Mathematics/Algebra/Divisibility.v#L15) · definition

```text
∏ R : CommutativeRing, R → Type
```

### divides_refl

[Line 19](../../../Mathematics/Algebra/Divisibility.v#L19) · definition

```text
∏ (R : CommutativeRing) (a : R), divides R a a
```

### divides_trans

[Line 21](../../../Mathematics/Algebra/Divisibility.v#L21) · definition

```text
∏ (R : CommutativeRing) (a b c : R), divides R a b → divides R b c → divides R a c
```

### one_unit

[Line 25](../../../Mathematics/Algebra/Divisibility.v#L25) · definition

```text
∏ R : CommutativeRing, unit R (CommutativeRing.one R)
```

### associate_symmetric

[Line 42](../../../Mathematics/Algebra/Divisibility.v#L42) · definition

```text
∏ (R : CommutativeRing) (a b : R), associated R a b → associated R b a
```

## Structures and generated fields

### IntegralDomainStructure.IntegralDomainStructure

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · inductive

```text
CommutativeRing → Type
```

### IntegralDomainStructure.Build_IntegralDomainStructure

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · constructor

```text
∏ R : CommutativeRing,
(CommutativeRing.one R = CommutativeRing.zero R → 0)
→ (∏ a : R,
   (a = CommutativeRing.zero R → 0)
   → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y)
  → IntegralDomainStructure R
```

### IntegralDomainStructure.IntegralDomainStructure_rect

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ (R : CommutativeRing) (P : IntegralDomainStructure R → Type),
(∏ (nontrivial : CommutativeRing.one R = CommutativeRing.zero R → 0)
 (cancel : ∏ a : R,
           (a = CommutativeRing.zero R → 0)
           → ∏ x y : R,
             CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y),
 P
   {|
     IntegralDomainStructure.nontrivial := nontrivial;
     IntegralDomainStructure.cancel := cancel
   |})
→ ∏ i : IntegralDomainStructure R, P i
```

### IntegralDomainStructure.IntegralDomainStructure_ind

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ (R : CommutativeRing) (P : IntegralDomainStructure R → Prop),
(∏ (nontrivial : CommutativeRing.one R = CommutativeRing.zero R → 0)
 (cancel : ∏ a : R,
           (a = CommutativeRing.zero R → 0)
           → ∏ x y : R,
             CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y),
 P
   {|
     IntegralDomainStructure.nontrivial := nontrivial;
     IntegralDomainStructure.cancel := cancel
   |})
→ ∏ i : IntegralDomainStructure R, P i
```

### IntegralDomainStructure.IntegralDomainStructure_rec

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ (R : CommutativeRing) (P : IntegralDomainStructure R → Set),
(∏ (nontrivial : CommutativeRing.one R = CommutativeRing.zero R → 0)
 (cancel : ∏ a : R,
           (a = CommutativeRing.zero R → 0)
           → ∏ x y : R,
             CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y),
 P
   {|
     IntegralDomainStructure.nontrivial := nontrivial;
     IntegralDomainStructure.cancel := cancel
   |})
→ ∏ i : IntegralDomainStructure R, P i
```

### IntegralDomainStructure.IntegralDomainStructure_sind

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ (R : CommutativeRing) (P : IntegralDomainStructure R → SProp),
(∏ (nontrivial : CommutativeRing.one R = CommutativeRing.zero R → 0)
 (cancel : ∏ a : R,
           (a = CommutativeRing.zero R → 0)
           → ∏ x y : R,
             CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y),
 P
   {|
     IntegralDomainStructure.nontrivial := nontrivial;
     IntegralDomainStructure.cancel := cancel
   |})
→ ∏ i : IntegralDomainStructure R, P i
```

### IntegralDomainStructure.nontrivial

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ {R : CommutativeRing},
IntegralDomainStructure R → CommutativeRing.one R = CommutativeRing.zero R → 0
```

### IntegralDomainStructure.cancel

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ {R : CommutativeRing},
IntegralDomainStructure R
→ ∏ a : R,
  (a = CommutativeRing.zero R → 0)
  → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y
```

### IntegralDomainStructure.nontrivial_pred

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ R : CommutativeRing, (CommutativeRing.one R = CommutativeRing.zero R → 0) → Type
```

### IntegralDomainStructure.pred

[Line 28](../../../Mathematics/Algebra/Divisibility.v#L28) · definition

```text
∏ R : CommutativeRing,
(∏ a : R,
 (a = CommutativeRing.zero R → 0)
 → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y)
→ Type
```

### BezoutGCD.BezoutGCD

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · inductive

```text
∏ R : CommutativeRing, R → R → Type
```

### BezoutGCD.Build_BezoutGCD

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · constructor

```text
∏ (R : CommutativeRing) (a b gcd : R),
divides R gcd a
→ divides R gcd b
  → ∏ left_coefficient right_coefficient : R,
    gcd =
    CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
      (CommutativeRing.mul R b right_coefficient)
    → BezoutGCD R a b
```

### BezoutGCD.BezoutGCD_rect

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a b : R) (P : BezoutGCD R a b → Type),
(∏ (gcd : R) (divides_left : divides R gcd a) (divides_right : divides R gcd b)
 (left_coefficient right_coefficient : R)
 (identity : gcd =
             CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
               (CommutativeRing.mul R b right_coefficient)),
 P
   {|
     BezoutGCD.gcd := gcd;
     BezoutGCD.divides_left := divides_left;
     BezoutGCD.divides_right := divides_right;
     BezoutGCD.left_coefficient := left_coefficient;
     BezoutGCD.right_coefficient := right_coefficient;
     BezoutGCD.identity := identity
   |})
→ ∏ b0 : BezoutGCD R a b, P b0
```

### BezoutGCD.BezoutGCD_ind

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a b : R) (P : BezoutGCD R a b → Prop),
(∏ (gcd : R) (divides_left : divides R gcd a) (divides_right : divides R gcd b)
 (left_coefficient right_coefficient : R)
 (identity : gcd =
             CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
               (CommutativeRing.mul R b right_coefficient)),
 P
   {|
     BezoutGCD.gcd := gcd;
     BezoutGCD.divides_left := divides_left;
     BezoutGCD.divides_right := divides_right;
     BezoutGCD.left_coefficient := left_coefficient;
     BezoutGCD.right_coefficient := right_coefficient;
     BezoutGCD.identity := identity
   |})
→ ∏ b0 : BezoutGCD R a b, P b0
```

### BezoutGCD.BezoutGCD_rec

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a b : R) (P : BezoutGCD R a b → Set),
(∏ (gcd : R) (divides_left : divides R gcd a) (divides_right : divides R gcd b)
 (left_coefficient right_coefficient : R)
 (identity : gcd =
             CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
               (CommutativeRing.mul R b right_coefficient)),
 P
   {|
     BezoutGCD.gcd := gcd;
     BezoutGCD.divides_left := divides_left;
     BezoutGCD.divides_right := divides_right;
     BezoutGCD.left_coefficient := left_coefficient;
     BezoutGCD.right_coefficient := right_coefficient;
     BezoutGCD.identity := identity
   |})
→ ∏ b0 : BezoutGCD R a b, P b0
```

### BezoutGCD.BezoutGCD_sind

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a b : R) (P : BezoutGCD R a b → SProp),
(∏ (gcd : R) (divides_left : divides R gcd a) (divides_right : divides R gcd b)
 (left_coefficient right_coefficient : R)
 (identity : gcd =
             CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
               (CommutativeRing.mul R b right_coefficient)),
 P
   {|
     BezoutGCD.gcd := gcd;
     BezoutGCD.divides_left := divides_left;
     BezoutGCD.divides_right := divides_right;
     BezoutGCD.left_coefficient := left_coefficient;
     BezoutGCD.right_coefficient := right_coefficient;
     BezoutGCD.identity := identity
   |})
→ ∏ b0 : BezoutGCD R a b, P b0
```

### BezoutGCD.gcd

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.divides_left

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
divides R (BezoutGCD.gcd b0) a
```

### BezoutGCD.divides_right

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
divides R (BezoutGCD.gcd b0) b
```

### BezoutGCD.left_coefficient

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.right_coefficient

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.identity

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
BezoutGCD.gcd b0 =
CommutativeRing.add R (CommutativeRing.mul R a (BezoutGCD.left_coefficient b0))
  (CommutativeRing.mul R b (BezoutGCD.right_coefficient b0))
```

### BezoutGCD.gcd_pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.divides_left_pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a : R), R → ∏ gcd : R, divides R gcd a → Type
```

### BezoutGCD.divides_right_pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ R : CommutativeRing, R → ∏ b gcd : R, divides R gcd b → Type
```

### BezoutGCD.left_coefficient_pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.right_coefficient_pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.pred

[Line 33](../../../Mathematics/Algebra/Divisibility.v#L33) · definition

```text
∏ (R : CommutativeRing) (a b gcd left_coefficient right_coefficient : R),
gcd =
CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
  (CommutativeRing.mul R b right_coefficient)
→ Type
```
