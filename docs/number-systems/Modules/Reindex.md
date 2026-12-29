# Reindex

[Comparing names and cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v)

```text
Require Import HoTTM.Mathematics.Algebra.Reindex.
```

## Definitions and results

### Reindex.zero

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L10) · definition

```text
∏ {A : Type} (R : CommutativeRing), A ≃ R → A
```

### Reindex.one

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L11) · definition

```text
∏ {A : Type} (R : CommutativeRing), A ≃ R → A
```

### Reindex.add

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L12) · definition

```text
∏ {A : Type} (R : CommutativeRing), A ≃ R → A → A → A
```

### Reindex.neg

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L13) · definition

```text
∏ {A : Type} (R : CommutativeRing), A ≃ R → A → A
```

### Reindex.mul

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L14) · definition

```text
∏ {A : Type} (R : CommutativeRing), A ≃ R → A → A → A
```

### Reindex.preserves_zero

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L15) · definition

```text
∏ {A : Type} (R : CommutativeRing) (e : A ≃ R),
e (Reindex.zero R e) = CommutativeRing.zero R
```

### Reindex.preserves_one

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L16) · definition

```text
∏ {A : Type} (R : CommutativeRing) (e : A ≃ R),
e (Reindex.one R e) = CommutativeRing.one R
```

### Reindex.preserves_add

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L17) · definition

```text
∏ {A : Type} (R : CommutativeRing) (e : A ≃ R) (x y : A),
e (Reindex.add R e x y) = CommutativeRing.add R (e x) (e y)
```

### Reindex.preserves_neg

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L18) · definition

```text
∏ {A : Type} (R : CommutativeRing) (e : A ≃ R) (x : A),
e (Reindex.neg R e x) = CommutativeRing.neg R (e x)
```

### Reindex.preserves_mul

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L19) · definition

```text
∏ {A : Type} (R : CommutativeRing) (e : A ≃ R) (x y : A),
e (Reindex.mul R e x y) = CommutativeRing.mul R (e x) (e y)
```

### Reindex.ring

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L20) · definition

```text
∏ {A : Type}, is_set A → ∏ R : CommutativeRing, A ≃ R → CommutativeRing
```

### Reindex.hom

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L44) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R),
RingHom (Reindex.ring s R e) R
```

### Reindex.lift

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L47) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R) {B : CommutativeRing}
(f : RingHom B R) (g : B → A),
(∏ x : B, e (g x) = f x) → RingHom B (Reindex.ring s R e)
```

### Reindex.field

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L61) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R),
FieldStructure R → FieldStructure (Reindex.ring s R e)
```

### Reindex.cone

[Line 71](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L71) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R),
PositiveCone R → PositiveCone (Reindex.ring s R e)
```

### Reindex.linear

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L82) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R) (P : PositiveCone R),
LinearOrderStructure P → LinearOrderStructure (Reindex.cone s R e P)
```

### Reindex.strict

[Line 90](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L90) · definition

```text
∏ {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ R) (P : PositiveCone R)
(x y : A), Order.lt (Reindex.cone s R e P) x y = Order.lt P (e x) (e y)
```

### OperationTransport.binary

[Line 98](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L98) · definition

```text
∏ {A B : Type} (e : A ≃ B) (f : B → B → B),
transport (λ X : Type ↦ X → X → X) (ua e)
  (λ x y : A ↦ Equiv.inverse e (f (e x) (e y))) =
f
```

### OperationTransport.unary

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L109) · definition

```text
∏ {A B : Type} (e : A ≃ B) (f : B → B),
transport (λ X : Type ↦ X → X) (ua e) (λ x : A ↦ Equiv.inverse e (f (e x))) = f
```

### OperationTransport.relation

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L119) · definition

```text
∏ {A B T : Type} (e : A ≃ B) (f : B → B → T),
transport (λ X : Type ↦ X → X → T) (ua e) (λ x y : A ↦ f (e x) (e y)) = f
```

## Notation in context

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L6) · `Local Notation back := (Equiv.inverse e).`

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L7) · `Local Notation plus := (CommutativeRing.add R).`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L8) · `Local Notation times := (CommutativeRing.mul R).`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L9) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Reindex.v#L70) · `Local Notation pos := (PositiveCone.positive P).`
