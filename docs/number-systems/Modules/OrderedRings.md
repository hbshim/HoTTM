# OrderedRings

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v)

```text
Require Import HoTTM.Mathematics.Algebra.OrderedRings.
```

## Definitions and results

### Order.sign

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L28) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → Type
```

### Order.difference

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L29) · definition

```text
∏ {R : CommutativeRing}, R → R → R
```

### Order.lt

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L30) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → R → HProp
```

### Order.le

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L31) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → R → HProp
```

### Order.apart

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L32) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → R → HProp
```

### Order.cancel

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L34) · definition

```text
∏ {R : CommutativeRing} (x y : R),
CommutativeRing.add R x (Order.difference y x) = y
```

### Order.cancel_opp

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L38) · definition

```text
∏ {R : CommutativeRing} (x y : R),
Order.difference (CommutativeRing.add R x y) x = y
```

### Order.chain

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L41) · definition

```text
∏ {R : CommutativeRing} (x y z : R),
CommutativeRing.add R (Order.difference y x) (Order.difference z y) =
Order.difference z x
```

### Order.opposite

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L45) · definition

```text
∏ {R : CommutativeRing} (x y : R),
CommutativeRing.neg R (Order.difference y x) = Order.difference x y
```

### Order.irreflexive

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L52) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (x : R), Order.lt P x x → 0
```

### Order.transitive

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L56) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) {x y z : R},
Order.lt P x y → Order.lt P y z → Order.lt P x z
```

### Order.weak

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L58) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) {x y : R},
Order.lt P x y → Order.le P x y
```

### Order.lt_zero

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L59) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (x : R),
Order.lt P (CommutativeRing.zero R) x ↔ PositiveCone.positive P x
```

### Order.translate

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L65) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (t x y : R),
Order.lt P x y → Order.lt P (CommutativeRing.add R t x) (CommutativeRing.add R t y)
```

### Order.multiply

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L73) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (t x y : R),
PositiveCone.positive P t
→ Order.lt P x y
  → Order.lt P (CommutativeRing.mul R t x) (CommutativeRing.mul R t y)
```

### Order.sign_is_prop

[Source](../../../Mathematics/Algebra/OrderedRings.v) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R) (x : R), is_prop (Order.sign P x)
```

The sign cases are disjoint. This gives uniqueness whenever a sign exists, without deciding the sign.

### Order.linear_of_sign

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L82) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
(∏ x : R, Order.sign P x) → LinearOrderStructure P
```

### Order.cotransitive

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L99) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x y z : R, Order.lt P x z → PropTrunc (Order.lt P x y + Order.lt P y z)
```

### Order.mixed

[Line 102](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L102) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ {x y z : R}, Order.le P x y → Order.lt P y z → Order.lt P x z
```

### Order.mixed_right

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L107) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ {x y z : R}, Order.lt P x y → Order.le P y z → Order.lt P x z
```

### Order.le_trans

[Line 112](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L112) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ {x y z : R}, Order.le P x y → Order.le P y z → Order.le P x z
```

### Order.antisymmetric

[Line 114](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L114) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P → ∏ {x y : R}, Order.le P x y → Order.le P y x → x = y
```

## Structures and generated fields

### PositiveCone.PositiveCone

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · inductive

```text
CommutativeRing → Type
```

### PositiveCone.Build_PositiveCone

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · constructor

```text
∏ (R : CommutativeRing) (positive : R → HProp),
(positive (CommutativeRing.zero R) → 0)
→ positive (CommutativeRing.one R)
  → (∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y))
    → (∏ x y : R, positive x → positive y → positive (CommutativeRing.mul R x y))
      → PositiveCone R
```

### PositiveCone.PositiveCone_rect

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R → Type),
(∏ (positive : R → HProp) (excludes_zero : positive (CommutativeRing.zero R) → 0)
 (contains_one : positive (CommutativeRing.one R))
 (sum : ∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y))
 (product : ∏ x y : R,
            positive x → positive y → positive (CommutativeRing.mul R x y)),
 P
   {|
     PositiveCone.positive := positive;
     PositiveCone.excludes_zero := excludes_zero;
     PositiveCone.contains_one := contains_one;
     PositiveCone.sum := sum;
     PositiveCone.product := product
   |})
→ ∏ p : PositiveCone R, P p
```

### PositiveCone.PositiveCone_ind

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R → Prop),
(∏ (positive : R → HProp) (excludes_zero : positive (CommutativeRing.zero R) → 0)
 (contains_one : positive (CommutativeRing.one R))
 (sum : ∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y))
 (product : ∏ x y : R,
            positive x → positive y → positive (CommutativeRing.mul R x y)),
 P
   {|
     PositiveCone.positive := positive;
     PositiveCone.excludes_zero := excludes_zero;
     PositiveCone.contains_one := contains_one;
     PositiveCone.sum := sum;
     PositiveCone.product := product
   |})
→ ∏ p : PositiveCone R, P p
```

### PositiveCone.PositiveCone_rec

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R → Set),
(∏ (positive : R → HProp) (excludes_zero : positive (CommutativeRing.zero R) → 0)
 (contains_one : positive (CommutativeRing.one R))
 (sum : ∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y))
 (product : ∏ x y : R,
            positive x → positive y → positive (CommutativeRing.mul R x y)),
 P
   {|
     PositiveCone.positive := positive;
     PositiveCone.excludes_zero := excludes_zero;
     PositiveCone.contains_one := contains_one;
     PositiveCone.sum := sum;
     PositiveCone.product := product
   |})
→ ∏ p : PositiveCone R, P p
```

### PositiveCone.PositiveCone_sind

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R → SProp),
(∏ (positive : R → HProp) (excludes_zero : positive (CommutativeRing.zero R) → 0)
 (contains_one : positive (CommutativeRing.one R))
 (sum : ∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y))
 (product : ∏ x y : R,
            positive x → positive y → positive (CommutativeRing.mul R x y)),
 P
   {|
     PositiveCone.positive := positive;
     PositiveCone.excludes_zero := excludes_zero;
     PositiveCone.contains_one := contains_one;
     PositiveCone.sum := sum;
     PositiveCone.product := product
   |})
→ ∏ p : PositiveCone R, P p
```

### PositiveCone.positive

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → HProp
```

### PositiveCone.excludes_zero

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ {R : CommutativeRing} (p : PositiveCone R),
PositiveCone.positive p (CommutativeRing.zero R) → 0
```

### PositiveCone.contains_one

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ {R : CommutativeRing} (p : PositiveCone R),
PositiveCone.positive p (CommutativeRing.one R)
```

### PositiveCone.sum

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ {R : CommutativeRing} (p : PositiveCone R) (x y : R),
PositiveCone.positive p x
→ PositiveCone.positive p y → PositiveCone.positive p (CommutativeRing.add R x y)
```

### PositiveCone.product

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ {R : CommutativeRing} (p : PositiveCone R) (x y : R),
PositiveCone.positive p x
→ PositiveCone.positive p y → PositiveCone.positive p (CommutativeRing.mul R x y)
```

### PositiveCone.positive_pred

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ R : CommutativeRing, (R → HProp) → Type
```

### PositiveCone.excludes_zero_pred

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (positive : R → HProp),
(positive (CommutativeRing.zero R) → 0) → Type
```

### PositiveCone.contains_one_pred

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (positive : R → HProp),
positive (CommutativeRing.one R) → Type
```

### PositiveCone.sum_pred

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (positive : R → HProp),
(∏ x y : R, positive x → positive y → positive (CommutativeRing.add R x y)) → Type
```

### PositiveCone.pred

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L7) · definition

```text
∏ (R : CommutativeRing) (positive : R → HProp),
(∏ x y : R, positive x → positive y → positive (CommutativeRing.mul R x y)) → Type
```

### LinearOrderStructure.LinearOrderStructure

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · inductive

```text
∏ {R : CommutativeRing}, PositiveCone R → Type
```

### LinearOrderStructure.Build_LinearOrderStructure

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · constructor

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
(∏ x : R,
 (PositiveCone.positive P x → 0)
 → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
   → x = CommutativeRing.zero R)
→ (∏ x y : R,
   PositiveCone.positive P (CommutativeRing.add R x y)
   → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y))
  → LinearOrderStructure P
```

### LinearOrderStructure.LinearOrderStructure_rect

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : LinearOrderStructure P → Type),
(∏
 (tight : ∏ x : R,
          (PositiveCone.positive P x → 0)
          → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
            → x = CommutativeRing.zero R)
 (split_sum : ∏ x y : R,
              PositiveCone.positive P (CommutativeRing.add R x y)
              → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y)),
 P0
   {|
     LinearOrderStructure.tight := tight;
     LinearOrderStructure.split_sum := split_sum
   |})
→ ∏ l : LinearOrderStructure P, P0 l
```

### LinearOrderStructure.LinearOrderStructure_ind

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : LinearOrderStructure P → Prop),
(∏
 (tight : ∏ x : R,
          (PositiveCone.positive P x → 0)
          → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
            → x = CommutativeRing.zero R)
 (split_sum : ∏ x y : R,
              PositiveCone.positive P (CommutativeRing.add R x y)
              → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y)),
 P0
   {|
     LinearOrderStructure.tight := tight;
     LinearOrderStructure.split_sum := split_sum
   |})
→ ∏ l : LinearOrderStructure P, P0 l
```

### LinearOrderStructure.LinearOrderStructure_rec

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : LinearOrderStructure P → Set),
(∏
 (tight : ∏ x : R,
          (PositiveCone.positive P x → 0)
          → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
            → x = CommutativeRing.zero R)
 (split_sum : ∏ x y : R,
              PositiveCone.positive P (CommutativeRing.add R x y)
              → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y)),
 P0
   {|
     LinearOrderStructure.tight := tight;
     LinearOrderStructure.split_sum := split_sum
   |})
→ ∏ l : LinearOrderStructure P, P0 l
```

### LinearOrderStructure.LinearOrderStructure_sind

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : LinearOrderStructure P → SProp),
(∏
 (tight : ∏ x : R,
          (PositiveCone.positive P x → 0)
          → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
            → x = CommutativeRing.zero R)
 (split_sum : ∏ x y : R,
              PositiveCone.positive P (CommutativeRing.add R x y)
              → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y)),
 P0
   {|
     LinearOrderStructure.tight := tight;
     LinearOrderStructure.split_sum := split_sum
   |})
→ ∏ l : LinearOrderStructure P, P0 l
```

### LinearOrderStructure.tight

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R},
LinearOrderStructure P
→ ∏ x : R,
  (PositiveCone.positive P x → 0)
  → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
    → x = CommutativeRing.zero R
```

### LinearOrderStructure.split_sum

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R},
LinearOrderStructure P
→ ∏ x y : R,
  PositiveCone.positive P (CommutativeRing.add R x y)
  → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y)
```

### LinearOrderStructure.tight_pred

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
(∏ x : R,
 (PositiveCone.positive P x → 0)
 → (PositiveCone.positive P (CommutativeRing.neg R x) → 0)
   → x = CommutativeRing.zero R)
→ Type
```

### LinearOrderStructure.pred

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L14) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
(∏ x y : R,
 PositiveCone.positive P (CommutativeRing.add R x y)
 → PropTrunc (PositiveCone.positive P x + PositiveCone.positive P y))
→ Type
```

## Notation in context

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L23) · `Local Notation pos := (PositiveCone.positive P).`

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L24) · `Local Notation zero := (CommutativeRing.zero R).`

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L25) · `Local Notation plus := (CommutativeRing.add R).`

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L26) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v#L27) · `Local Notation times := (CommutativeRing.mul R).`
