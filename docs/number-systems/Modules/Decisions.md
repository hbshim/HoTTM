# Decisions

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v)

```text
Require Import HoTTM.Mathematics.Decisions.
```

## Definitions and results

### map_small_eq

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L4) · definition

```text
∏ {A B : Type} (f : A → B) {x y : A}, x = y → f x = f y
```

### equivalence_from_inverses

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L7) · definition

```text
∏ {A B : Type} (f : A → B) (g : B → A),
(∏ x : A, x = g (f x)) → (∏ y : B, f (g y) = y) → A ≃ B
```

### subtype_eq

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L11) · definition

```text
∏ {A : Type} {P : A → Type},
(∏ a : A, is_prop (P a)) → ∏ {u v : ∑ a : A, P a}, u.1 = v.1 → u = v
```

### subtype_is_set

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L15) · definition

```text
∏ {A : Type}, is_set A → ∏ P : A → HProp, is_set (∑ x : A, P x)
```

### forall_prop

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L21) · definition

```text
∏ {A : Type} {P : A → Type}, (∏ a : A, is_prop (P a)) → is_prop (∏ a : A, P a)
```

### disprove

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L24) · definition

```text
∏ {A : Type}, 0 → A
```

### unequal

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L25) · definition

```text
∏ {A : Type}, A → A → Type
```

### decidable

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L26) · definition

```text
Type → Type
```

### equality_decision

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L27) · definition

```text
Type → Type
```

### decide_along

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L29) · definition

```text
∏ {A B : Type}, (A → B) → (B → A) → decidable A → decidable B
```

### selected_eq

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L32) · definition

```text
∏ {A : Type} {x y : A}, decidable (x = y) → x = y → x = y
```

### selected_eq_constant

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L34) · definition

```text
∏ {A : Type} {x y : A} (d : decidable (x = y)) (p q : x = y),
selected_eq d p = selected_eq d q
```

### selected_eq_normalizes

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L37) · definition

```text
∏ {A : Type} (d : equality_decision A) {x y : A} (p : x = y),
((selected_eq (d x x) (refl x)) ⁻¹ · selected_eq (d x y) p)%eq = p
```

### decidable_equality_is_set

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L40) · definition

```text
∏ {A : Type}, equality_decision A → is_set A
```

### choose_if

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L45) · definition

```text
∏ {P A : Type}, decidable P → A → A → A
```

### choose_yes

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L47) · definition

```text
∏ {P A : Type} (d : decidable P), P → ∏ a b : A, choose_if d a b = a
```

### choose_no

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L49) · definition

```text
∏ {P A : Type} (d : decidable P), (P → 0) → ∏ a b : A, choose_if d a b = b
```

### injective

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Decisions.v#L52) · definition

```text
∏ {A B : Type}, (A → B) → Type
```
