# Fields

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v)

```text
Require Import HoTTM.Mathematics.Algebra.Fields.
```

## Definitions and results

### left_one

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L13) · definition

```text
∏ (R : CommutativeRing) (x : R),
CommutativeRing.mul R (CommutativeRing.one R) x = x
```

### left_zero

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L14) · definition

```text
∏ (R : CommutativeRing) (x : R),
CommutativeRing.add R (CommutativeRing.zero R) x = x
```

### additive_group

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L15) · definition

```text
CommutativeRing → Group
```

### times_zero

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L27) · definition

```text
∏ (R : CommutativeRing) (x : R),
CommutativeRing.mul R x (CommutativeRing.zero R) = CommutativeRing.zero R
```

### ring_interchange

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L32) · definition

```text
∏ (R : CommutativeRing) (a b c d : R),
CommutativeRing.mul R (CommutativeRing.mul R a b) (CommutativeRing.mul R c d) =
CommutativeRing.mul R (CommutativeRing.mul R a c) (CommutativeRing.mul R b d)
```

### inverse_unique

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L37) · definition

```text
∏ (R : CommutativeRing) (a b c : R),
CommutativeRing.one R = CommutativeRing.mul R a b
→ CommutativeRing.one R = CommutativeRing.mul R a c → b = c
```

### unit_is_prop

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L41) · definition

```text
∏ (R : CommutativeRing) (x : R), is_prop (Divisibility.unit R x)
```

### ring_unit_product

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L44) · definition

```text
∏ (R : CommutativeRing) {x y : R},
Divisibility.unit R x
→ Divisibility.unit R y → Divisibility.unit R (CommutativeRing.mul R x y)
```

### Units

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L47) · definition

```text
CommutativeRing → Type
```

### unit_value

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L48) · definition

```text
∏ R : CommutativeRing, Units R → R
```

### units_group

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L50) · definition

```text
CommutativeRing → Group
```

### unit_value_product

[Line 69](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L69) · definition

```text
∏ (R : CommutativeRing) (u v : Units R),
unit_value R (Group.multiply (units_group R) u v) = CommutativeRing.mul R u.1 v.1
```

### unit_value_power

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L70) · definition

```text
∏ (R : CommutativeRing) (u : Units R) (n : ℕ),
unit_value R (group_power (units_group R) u n) = ring_power R u.1 n
```

## Structures and generated fields

### FieldStructure.FieldStructure

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · inductive

```text
CommutativeRing → Type
```

### FieldStructure.Build_FieldStructure

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · constructor

```text
∏ R : CommutativeRing,
unequal (CommutativeRing.one R) (CommutativeRing.zero R)
→ (∏ x : R, unequal x (CommutativeRing.zero R) → Divisibility.unit R x)
  → FieldStructure R
```

### FieldStructure.FieldStructure_rect

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ (R : CommutativeRing) (P : FieldStructure R → Type),
(∏ (nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R))
 (invert_nonzero : ∏ x : R,
                   unequal x (CommutativeRing.zero R) → Divisibility.unit R x),
 P
   {|
     FieldStructure.nontrivial := nontrivial;
     FieldStructure.invert_nonzero := invert_nonzero
   |})
→ ∏ f0 : FieldStructure R, P f0
```

### FieldStructure.FieldStructure_ind

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ (R : CommutativeRing) (P : FieldStructure R → Prop),
(∏ (nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R))
 (invert_nonzero : ∏ x : R,
                   unequal x (CommutativeRing.zero R) → Divisibility.unit R x),
 P
   {|
     FieldStructure.nontrivial := nontrivial;
     FieldStructure.invert_nonzero := invert_nonzero
   |})
→ ∏ f0 : FieldStructure R, P f0
```

### FieldStructure.FieldStructure_rec

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ (R : CommutativeRing) (P : FieldStructure R → Set),
(∏ (nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R))
 (invert_nonzero : ∏ x : R,
                   unequal x (CommutativeRing.zero R) → Divisibility.unit R x),
 P
   {|
     FieldStructure.nontrivial := nontrivial;
     FieldStructure.invert_nonzero := invert_nonzero
   |})
→ ∏ f0 : FieldStructure R, P f0
```

### FieldStructure.FieldStructure_sind

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ (R : CommutativeRing) (P : FieldStructure R → SProp),
(∏ (nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R))
 (invert_nonzero : ∏ x : R,
                   unequal x (CommutativeRing.zero R) → Divisibility.unit R x),
 P
   {|
     FieldStructure.nontrivial := nontrivial;
     FieldStructure.invert_nonzero := invert_nonzero
   |})
→ ∏ f0 : FieldStructure R, P f0
```

### FieldStructure.nontrivial

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R → unequal (CommutativeRing.one R) (CommutativeRing.zero R)
```

### FieldStructure.invert_nonzero

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R
→ ∏ x : R, unequal x (CommutativeRing.zero R) → Divisibility.unit R x
```

### FieldStructure.nontrivial_pred

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ R : CommutativeRing,
unequal (CommutativeRing.one R) (CommutativeRing.zero R) → Type
```

### FieldStructure.pred

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L77) · definition

```text
∏ R : CommutativeRing,
(∏ x : R, unequal x (CommutativeRing.zero R) → Divisibility.unit R x) → Type
```

## Notation in context

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L8) · `Local Notation "1" := (CommutativeRing.one R) : fermat_ring_scope.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L9) · `Local Notation "0" := (CommutativeRing.zero R) : fermat_ring_scope.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L11) · `Local Infix "⊞" := (CommutativeRing.add R) (at level 50, left associativity) : fermat_ring_scope.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Fields.v#L12) · `Local Infix "⊠" := (CommutativeRing.mul R) (at level 40, left associativity) : fermat_ring_scope.`
