# Divisibility

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v)

```text
Require Import HoTTM.Mathematics.Algebra.Divisibility.
```

## Definitions and results

### divides

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L6) · definition

```text
∏ R : CommutativeRing, R → R → Type
```

### unit

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L8) · definition

```text
∏ R : CommutativeRing, R → Type
```

### associated

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L11) · definition

```text
∏ R : CommutativeRing, R → R → Type
```

### irreducible

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L14) · definition

```text
∏ R : CommutativeRing, R → Type
```

### prime

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L17) · definition

```text
∏ R : CommutativeRing, R → Type
```

### divides_refl

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L21) · definition

```text
∏ (R : CommutativeRing) (a : R), divides R a a
```

### divides_trans

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L23) · definition

```text
∏ (R : CommutativeRing) (a b c : R), divides R a b → divides R b c → divides R a c
```

### one_unit

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L27) · definition

```text
∏ R : CommutativeRing, unit R (CommutativeRing.one R)
```

### associate_symmetric

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L45) · definition

```text
∏ (R : CommutativeRing) (a b : R), associated R a b → associated R b a
```

## Structures and generated fields

### IntegralDomainStructure.IntegralDomainStructure

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · inductive

```text
CommutativeRing → Type
```

### IntegralDomainStructure.Build_IntegralDomainStructure

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · constructor

```text
∏ R : CommutativeRing,
(CommutativeRing.one R = CommutativeRing.zero R → 0)
→ (∏ a : R,
   (a = CommutativeRing.zero R → 0)
   → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y)
  → IntegralDomainStructure R
```

### IntegralDomainStructure.IntegralDomainStructure_rect

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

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

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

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

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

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

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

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

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

```text
∏ {R : CommutativeRing},
IntegralDomainStructure R → CommutativeRing.one R = CommutativeRing.zero R → 0
```

### IntegralDomainStructure.cancel

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

```text
∏ {R : CommutativeRing},
IntegralDomainStructure R
→ ∏ a : R,
  (a = CommutativeRing.zero R → 0)
  → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y
```

### IntegralDomainStructure.nontrivial_pred

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

```text
∏ R : CommutativeRing, (CommutativeRing.one R = CommutativeRing.zero R → 0) → Type
```

### IntegralDomainStructure.pred

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L30) · definition

```text
∏ R : CommutativeRing,
(∏ a : R,
 (a = CommutativeRing.zero R → 0)
 → ∏ x y : R, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x = y)
→ Type
```

### BezoutGCD.BezoutGCD

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · inductive

```text
∏ R : CommutativeRing, R → R → Type
```

### BezoutGCD.Build_BezoutGCD

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · constructor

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

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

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

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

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

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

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

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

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

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.divides_left

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
divides R (BezoutGCD.gcd b0) a
```

### BezoutGCD.divides_right

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
divides R (BezoutGCD.gcd b0) b
```

### BezoutGCD.left_coefficient

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.right_coefficient

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R}, BezoutGCD R a b → R
```

### BezoutGCD.identity

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ {R : CommutativeRing} {a b : R} (b0 : BezoutGCD R a b),
BezoutGCD.gcd b0 =
CommutativeRing.add R (CommutativeRing.mul R a (BezoutGCD.left_coefficient b0))
  (CommutativeRing.mul R b (BezoutGCD.right_coefficient b0))
```

### BezoutGCD.gcd_pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.divides_left_pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ (R : CommutativeRing) (a : R), R → ∏ gcd : R, divides R gcd a → Type
```

### BezoutGCD.divides_right_pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ R : CommutativeRing, R → ∏ b gcd : R, divides R gcd b → Type
```

### BezoutGCD.left_coefficient_pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.right_coefficient_pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ R : CommutativeRing, R → R → R → Type
```

### BezoutGCD.pred

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Divisibility.v#L36) · definition

```text
∏ (R : CommutativeRing) (a b gcd left_coefficient right_coefficient : R),
gcd =
CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
  (CommutativeRing.mul R b right_coefficient)
→ Type
```
