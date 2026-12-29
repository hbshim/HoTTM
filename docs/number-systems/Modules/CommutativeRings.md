# CommutativeRings

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v)

```text
Require Import HoTTM.Mathematics.Algebra.CommutativeRings.
```

## Definitions and results

### ring_power

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L28) · definition

```text
∏ R : CommutativeRing, R → ℕ → R
```

### hom_ring_power

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L30) · definition

```text
∏ {R S : CommutativeRing} (f : RingHom R S) (x : R) (n : ℕ),
f (ring_power R x n) = ring_power S (f x) n
```

## Structures and generated fields

### CommutativeRing.CommutativeRing

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · inductive

```text
Type
```

### CommutativeRing.Build_CommutativeRing

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ (zero one : carrier) (add : carrier → carrier → carrier)
  (neg : carrier → carrier) (mul : carrier → carrier → carrier),
  (∏ x y : carrier, add x y = add y x)
  → (∏ x y z : carrier, add (add x y) z = add x (add y z))
    → (∏ x : carrier, add x zero = x)
      → (∏ x : carrier, add x (neg x) = zero)
        → (∏ x y : carrier, mul x y = mul y x)
          → (∏ x y z : carrier, mul (mul x y) z = mul x (mul y z))
            → (∏ x : carrier, mul x one = x)
              → (∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
                → CommutativeRing
```

### CommutativeRing.CommutativeRing_rect

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ P : CommutativeRing → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero one : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (mul : carrier → carrier → carrier)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (add_zero : ∏ x : carrier, add x zero = x)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (mul_comm : ∏ x y : carrier, mul x y = mul y x)
 (mul_assoc : ∏ x y z : carrier, mul (mul x y) z = mul x (mul y z))
 (mul_one : ∏ x : carrier, mul x one = x)
 (distrib : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)),
 P
   {|
     CommutativeRing.carrier := carrier;
     CommutativeRing.carrier_set := carrier_set;
     CommutativeRing.zero := zero;
     CommutativeRing.one := one;
     CommutativeRing.add := add;
     CommutativeRing.neg := neg;
     CommutativeRing.mul := mul;
     CommutativeRing.add_comm := add_comm;
     CommutativeRing.add_assoc := add_assoc;
     CommutativeRing.add_zero := add_zero;
     CommutativeRing.add_neg := add_neg;
     CommutativeRing.mul_comm := mul_comm;
     CommutativeRing.mul_assoc := mul_assoc;
     CommutativeRing.mul_one := mul_one;
     CommutativeRing.distrib := distrib
   |})
→ ∏ c : CommutativeRing, P c
```

### CommutativeRing.CommutativeRing_ind

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ P : CommutativeRing → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero one : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (mul : carrier → carrier → carrier)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (add_zero : ∏ x : carrier, add x zero = x)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (mul_comm : ∏ x y : carrier, mul x y = mul y x)
 (mul_assoc : ∏ x y z : carrier, mul (mul x y) z = mul x (mul y z))
 (mul_one : ∏ x : carrier, mul x one = x)
 (distrib : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)),
 P
   {|
     CommutativeRing.carrier := carrier;
     CommutativeRing.carrier_set := carrier_set;
     CommutativeRing.zero := zero;
     CommutativeRing.one := one;
     CommutativeRing.add := add;
     CommutativeRing.neg := neg;
     CommutativeRing.mul := mul;
     CommutativeRing.add_comm := add_comm;
     CommutativeRing.add_assoc := add_assoc;
     CommutativeRing.add_zero := add_zero;
     CommutativeRing.add_neg := add_neg;
     CommutativeRing.mul_comm := mul_comm;
     CommutativeRing.mul_assoc := mul_assoc;
     CommutativeRing.mul_one := mul_one;
     CommutativeRing.distrib := distrib
   |})
→ ∏ c : CommutativeRing, P c
```

### CommutativeRing.CommutativeRing_rec

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ P : CommutativeRing → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero one : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (mul : carrier → carrier → carrier)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (add_zero : ∏ x : carrier, add x zero = x)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (mul_comm : ∏ x y : carrier, mul x y = mul y x)
 (mul_assoc : ∏ x y z : carrier, mul (mul x y) z = mul x (mul y z))
 (mul_one : ∏ x : carrier, mul x one = x)
 (distrib : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)),
 P
   {|
     CommutativeRing.carrier := carrier;
     CommutativeRing.carrier_set := carrier_set;
     CommutativeRing.zero := zero;
     CommutativeRing.one := one;
     CommutativeRing.add := add;
     CommutativeRing.neg := neg;
     CommutativeRing.mul := mul;
     CommutativeRing.add_comm := add_comm;
     CommutativeRing.add_assoc := add_assoc;
     CommutativeRing.add_zero := add_zero;
     CommutativeRing.add_neg := add_neg;
     CommutativeRing.mul_comm := mul_comm;
     CommutativeRing.mul_assoc := mul_assoc;
     CommutativeRing.mul_one := mul_one;
     CommutativeRing.distrib := distrib
   |})
→ ∏ c : CommutativeRing, P c
```

### CommutativeRing.CommutativeRing_sind

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ P : CommutativeRing → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero one : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (mul : carrier → carrier → carrier)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (add_zero : ∏ x : carrier, add x zero = x)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (mul_comm : ∏ x y : carrier, mul x y = mul y x)
 (mul_assoc : ∏ x y z : carrier, mul (mul x y) z = mul x (mul y z))
 (mul_one : ∏ x : carrier, mul x one = x)
 (distrib : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)),
 P
   {|
     CommutativeRing.carrier := carrier;
     CommutativeRing.carrier_set := carrier_set;
     CommutativeRing.zero := zero;
     CommutativeRing.one := one;
     CommutativeRing.add := add;
     CommutativeRing.neg := neg;
     CommutativeRing.mul := mul;
     CommutativeRing.add_comm := add_comm;
     CommutativeRing.add_assoc := add_assoc;
     CommutativeRing.add_zero := add_zero;
     CommutativeRing.add_neg := add_neg;
     CommutativeRing.mul_comm := mul_comm;
     CommutativeRing.mul_assoc := mul_assoc;
     CommutativeRing.mul_one := mul_one;
     CommutativeRing.distrib := distrib
   |})
→ ∏ c : CommutativeRing, P c
```

### CommutativeRing.carrier

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
CommutativeRing → Type
```

### CommutativeRing.carrier_set

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, is_set c
```

### CommutativeRing.zero

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, c
```

### CommutativeRing.one

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, c
```

### CommutativeRing.add

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, c → c → c
```

### CommutativeRing.neg

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, c → c
```

### CommutativeRing.mul

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ c : CommutativeRing, c → c → c
```

### CommutativeRing.add_comm

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x y : c),
CommutativeRing.add c x y = CommutativeRing.add c y x
```

### CommutativeRing.add_assoc

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x y z : c),
CommutativeRing.add c (CommutativeRing.add c x y) z =
CommutativeRing.add c x (CommutativeRing.add c y z)
```

### CommutativeRing.add_zero

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x : c),
CommutativeRing.add c x (CommutativeRing.zero c) = x
```

### CommutativeRing.add_neg

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x : c),
CommutativeRing.add c x (CommutativeRing.neg c x) = CommutativeRing.zero c
```

### CommutativeRing.mul_comm

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x y : c),
CommutativeRing.mul c x y = CommutativeRing.mul c y x
```

### CommutativeRing.mul_assoc

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x y z : c),
CommutativeRing.mul c (CommutativeRing.mul c x y) z =
CommutativeRing.mul c x (CommutativeRing.mul c y z)
```

### CommutativeRing.mul_one

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x : c),
CommutativeRing.mul c x (CommutativeRing.one c) = x
```

### CommutativeRing.distrib

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (c : CommutativeRing) (x y z : c),
CommutativeRing.mul c x (CommutativeRing.add c y z) =
CommutativeRing.add c (CommutativeRing.mul c x y) (CommutativeRing.mul c x z)
```

### CommutativeRing.carrier_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
Type → Type
```

### CommutativeRing.carrier_set_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### CommutativeRing.zero_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, carrier → Type
```

### CommutativeRing.one_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, carrier → Type
```

### CommutativeRing.add_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### CommutativeRing.neg_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, (carrier → carrier) → Type
```

### CommutativeRing.mul_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### CommutativeRing.add_comm_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (add : carrier → carrier → carrier),
(∏ x y : carrier, add x y = add y x) → Type
```

### CommutativeRing.add_assoc_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (add : carrier → carrier → carrier),
(∏ x y z : carrier, add (add x y) z = add x (add y z)) → Type
```

### CommutativeRing.add_zero_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier),
(∏ x : carrier, add x zero = x) → Type
```

### CommutativeRing.add_neg_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier)
(neg : carrier → carrier), (∏ x : carrier, add x (neg x) = zero) → Type
```

### CommutativeRing.mul_comm_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (mul : carrier → carrier → carrier),
(∏ x y : carrier, mul x y = mul y x) → Type
```

### CommutativeRing.mul_assoc_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (mul : carrier → carrier → carrier),
(∏ x y z : carrier, mul (mul x y) z = mul x (mul y z)) → Type
```

### CommutativeRing.mul_one_pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (one : carrier) (mul : carrier → carrier → carrier),
(∏ x : carrier, mul x one = x) → Type
```

### CommutativeRing.pred

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L3) · definition

```text
∏ (carrier : Type) (add mul : carrier → carrier → carrier),
(∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)) → Type
```

### RingHom.RingHom

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · inductive

```text
CommutativeRing → CommutativeRing → Type
```

### RingHom.Build_RingHom

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · constructor

```text
∏ (R S : CommutativeRing) (map : R → S),
map (CommutativeRing.zero R) = CommutativeRing.zero S
→ map (CommutativeRing.one R) = CommutativeRing.one S
  → (∏ x y : R,
     map (CommutativeRing.add R x y) = CommutativeRing.add S (map x) (map y))
    → (∏ x : R, map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x))
      → (∏ x y : R,
         map (CommutativeRing.mul R x y) = CommutativeRing.mul S (map x) (map y))
        → RingHom R S
```

### RingHom.RingHom_rect

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (P : RingHom R S → Type),
(∏ (map : R → S)
 (preserves_zero : map (CommutativeRing.zero R) = CommutativeRing.zero S)
 (preserves_one : map (CommutativeRing.one R) = CommutativeRing.one S)
 (preserves_add : ∏ x y : R,
                  map (CommutativeRing.add R x y) =
                  CommutativeRing.add S (map x) (map y))
 (preserves_neg : ∏ x : R,
                  map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x))
 (preserves_mul : ∏ x y : R,
                  map (CommutativeRing.mul R x y) =
                  CommutativeRing.mul S (map x) (map y)),
 P
   {|
     RingHom.map := map;
     RingHom.preserves_zero := preserves_zero;
     RingHom.preserves_one := preserves_one;
     RingHom.preserves_add := preserves_add;
     RingHom.preserves_neg := preserves_neg;
     RingHom.preserves_mul := preserves_mul
   |})
→ ∏ r : RingHom R S, P r
```

### RingHom.RingHom_ind

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (P : RingHom R S → Prop),
(∏ (map : R → S)
 (preserves_zero : map (CommutativeRing.zero R) = CommutativeRing.zero S)
 (preserves_one : map (CommutativeRing.one R) = CommutativeRing.one S)
 (preserves_add : ∏ x y : R,
                  map (CommutativeRing.add R x y) =
                  CommutativeRing.add S (map x) (map y))
 (preserves_neg : ∏ x : R,
                  map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x))
 (preserves_mul : ∏ x y : R,
                  map (CommutativeRing.mul R x y) =
                  CommutativeRing.mul S (map x) (map y)),
 P
   {|
     RingHom.map := map;
     RingHom.preserves_zero := preserves_zero;
     RingHom.preserves_one := preserves_one;
     RingHom.preserves_add := preserves_add;
     RingHom.preserves_neg := preserves_neg;
     RingHom.preserves_mul := preserves_mul
   |})
→ ∏ r : RingHom R S, P r
```

### RingHom.RingHom_rec

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (P : RingHom R S → Set),
(∏ (map : R → S)
 (preserves_zero : map (CommutativeRing.zero R) = CommutativeRing.zero S)
 (preserves_one : map (CommutativeRing.one R) = CommutativeRing.one S)
 (preserves_add : ∏ x y : R,
                  map (CommutativeRing.add R x y) =
                  CommutativeRing.add S (map x) (map y))
 (preserves_neg : ∏ x : R,
                  map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x))
 (preserves_mul : ∏ x y : R,
                  map (CommutativeRing.mul R x y) =
                  CommutativeRing.mul S (map x) (map y)),
 P
   {|
     RingHom.map := map;
     RingHom.preserves_zero := preserves_zero;
     RingHom.preserves_one := preserves_one;
     RingHom.preserves_add := preserves_add;
     RingHom.preserves_neg := preserves_neg;
     RingHom.preserves_mul := preserves_mul
   |})
→ ∏ r : RingHom R S, P r
```

### RingHom.RingHom_sind

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (P : RingHom R S → SProp),
(∏ (map : R → S)
 (preserves_zero : map (CommutativeRing.zero R) = CommutativeRing.zero S)
 (preserves_one : map (CommutativeRing.one R) = CommutativeRing.one S)
 (preserves_add : ∏ x y : R,
                  map (CommutativeRing.add R x y) =
                  CommutativeRing.add S (map x) (map y))
 (preserves_neg : ∏ x : R,
                  map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x))
 (preserves_mul : ∏ x y : R,
                  map (CommutativeRing.mul R x y) =
                  CommutativeRing.mul S (map x) (map y)),
 P
   {|
     RingHom.map := map;
     RingHom.preserves_zero := preserves_zero;
     RingHom.preserves_one := preserves_one;
     RingHom.preserves_add := preserves_add;
     RingHom.preserves_neg := preserves_neg;
     RingHom.preserves_mul := preserves_mul
   |})
→ ∏ r : RingHom R S, P r
```

### RingHom.map

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing}, RingHom R S → R → S
```

### RingHom.preserves_zero

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing} (r : RingHom R S),
r (CommutativeRing.zero R) = CommutativeRing.zero S
```

### RingHom.preserves_one

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing} (r : RingHom R S),
r (CommutativeRing.one R) = CommutativeRing.one S
```

### RingHom.preserves_add

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing} (r : RingHom R S) (x y : R),
r (CommutativeRing.add R x y) = CommutativeRing.add S (r x) (r y)
```

### RingHom.preserves_neg

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing} (r : RingHom R S) (x : R),
r (CommutativeRing.neg R x) = CommutativeRing.neg S (r x)
```

### RingHom.preserves_mul

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ {R S : CommutativeRing} (r : RingHom R S) (x y : R),
r (CommutativeRing.mul R x y) = CommutativeRing.mul S (r x) (r y)
```

### RingHom.map_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ R S : CommutativeRing, (R → S) → Type
```

### RingHom.preserves_zero_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (map : R → S),
map (CommutativeRing.zero R) = CommutativeRing.zero S → Type
```

### RingHom.preserves_one_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (map : R → S),
map (CommutativeRing.one R) = CommutativeRing.one S → Type
```

### RingHom.preserves_add_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (map : R → S),
(∏ x y : R, map (CommutativeRing.add R x y) = CommutativeRing.add S (map x) (map y))
→ Type
```

### RingHom.preserves_neg_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (map : R → S),
(∏ x : R, map (CommutativeRing.neg R x) = CommutativeRing.neg S (map x)) → Type
```

### RingHom.pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/CommutativeRings.v#L21) · definition

```text
∏ (R S : CommutativeRing) (map : R → S),
(∏ x y : R, map (CommutativeRing.mul R x y) = CommutativeRing.mul S (map x) (map y))
→ Type
```
