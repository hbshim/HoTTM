# FiniteFields

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v)

```text
Require Import HoTTM.Mathematics.Algebra.FiniteFields.
```

## Definitions and results

### decide_unit

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L11) · definition

```text
∏ R : CommutativeRing, is_finite R → ∏ a : R, decidable (Divisibility.unit R a)
```

### finite_units

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L14) · definition

```text
∏ R : CommutativeRing, is_finite R → group_is_finite (units_group R)
```

### unit_power_cardinal

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L16) · definition

```text
∏ (R : CommutativeRing) (f : is_finite R) (a : R),
Divisibility.unit R a
→ ring_power R a (cardinal (finite_units R f)) = CommutativeRing.one R
```

### unit_nonzero

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L23) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R
→ ∏ x : R, Divisibility.unit R x → unequal x (CommutativeRing.zero R)
```

### field_units_nonzero

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L26) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R → Units R ≃ punctured (CommutativeRing.zero R)
```

### field_cardinal_units

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L34) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R
→ ∏ f : is_finite R, cardinal f = Nat.succ (cardinal (finite_units R f))
```

### finite_field_power

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L40) · definition

```text
∏ {R : CommutativeRing},
FieldStructure R → ∏ (f : is_finite R) (x : R), ring_power R x (cardinal f) = x
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L8) · `Local Notation "1" := (CommutativeRing.one R) : fermat_ring_scope.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteFields.v#L9) · `Local Infix "⊠" := (CommutativeRing.mul R) (at level 40, left associativity) : fermat_ring_scope.`
