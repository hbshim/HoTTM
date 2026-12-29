# Dedekind

[A real number from its lower rationals](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v)

```text
Require Import HoTTM.Mathematics.Analysis.Dedekind.
```

## Definitions and results

### Dedekind.upper_side

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L15) · definition

```text
Subset RationalScale.Q → RationalScale.Q → HProp
```

### Dedekind.inhabited

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L17) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.bounded

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L18) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.downward

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L19) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.rounded

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L22) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.located

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L24) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.upper

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L37) · definition

```text
Dedekind.Real.Real → RationalScale.Q → HProp
```

### Dedekind.le

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L38) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → HProp
```

### Dedekind.lt

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L39) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → HProp
```

### Dedekind.ext

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L41) · definition

```text
∏ x y : Dedekind.Real.Real, Dedekind.le x y → Dedekind.le y x → x = y
```

### Dedekind.carrier_set

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L52) · definition

```text
is_set Dedekind.Real.Real
```

### Dedekind.upper_intro

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L58) · definition

```text
∏ {L : Subset RationalScale.Q} {q r : RationalScale.Q},
RationalScale.lt r q → (L r → 0) → Dedekind.upper_side L q
```

### Dedekind.upper_inhabited

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L60) · definition

```text
∏ x : Dedekind.Real.Real, Dedekind.inhabited (Dedekind.upper x)
```

### Dedekind.upper_rounded

[Line 66](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L66) · definition

```text
∏ (x : Dedekind.Real.Real) (q : RationalScale.Q),
Dedekind.upper x q
→ exists_merely
    (λ r : Scale.ring RationalScale.line
     ↦ RationalScale.lt r q × Dedekind.upper x r)
```

### Dedekind.separated

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L73) · definition

```text
∏ (x : Dedekind.Real.Real) (p q : RationalScale.Q),
Dedekind.Real.lower x p → Dedekind.upper x q → RationalScale.lt p q
```

### Dedekind.rational

[Line 78](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L78) · definition

```text
RationalScale.Q → Dedekind.Real.Real
```

### Dedekind.rational_order

[Line 91](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L91) · definition

```text
∏ a b : RationalScale.Q,
Dedekind.le (Dedekind.rational a) (Dedekind.rational b) ↔ RationalScale.le a b
```

### Dedekind.rational_injective

[Line 97](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L97) · definition

```text
∏ a b : RationalScale.Q, Dedekind.rational a = Dedekind.rational b → a = b
```

### Dedekind.union

[Line 106](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L106) · definition

```text
∏ {I : Type}, (I → Dedekind.Real.Real) → Subset RationalScale.Q
```

### Dedekind.upper_bound

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L107) · definition

```text
∏ {I : Type}, (I → Dedekind.Real.Real) → Dedekind.Real.Real → Type
```

### Dedekind.supremum

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L109) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real),
PropTrunc I
→ ∏ b : Dedekind.Real.Real,
  Dedekind.upper_bound x b
  → Dedekind.located (Dedekind.union x) → Dedekind.Real.Real
```

### Dedekind.least

[Line 128](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L128) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real) (nonempty : PropTrunc I)
(b : Dedekind.Real.Real) (bound : Dedekind.upper_bound x b)
(loc : Dedekind.located (Dedekind.union x)),
let s := Dedekind.supremum x nonempty b bound loc in
Dedekind.upper_bound x s
× (∏ z : Dedekind.Real.Real, Dedekind.upper_bound x z → Dedekind.le s z)
```

### Dedekind.classical_location

[Line 135](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L135) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real), Dedekind.located (Dedekind.union x)
```

## Structures and generated fields

### Dedekind.Real.Real

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · inductive

```text
Type
```

### Dedekind.Real.Build_Real

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · constructor

```text
∏ lower : Subset RationalScale.Q,
Dedekind.inhabited lower
→ Dedekind.bounded lower
  → Dedekind.downward lower
    → Dedekind.rounded lower → Dedekind.located lower → Dedekind.Real.Real
```

### Dedekind.Real.Real_rect

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ P : Dedekind.Real.Real → Type,
(∏ (lower : Subset RationalScale.Q) (has_lower : Dedekind.inhabited lower)
 (has_bound : Dedekind.bounded lower) (down : Dedekind.downward lower)
 (round : Dedekind.rounded lower) (locate : Dedekind.located lower),
 P
   {|
     Dedekind.Real.lower := lower;
     Dedekind.Real.has_lower := has_lower;
     Dedekind.Real.has_bound := has_bound;
     Dedekind.Real.down := down;
     Dedekind.Real.round := round;
     Dedekind.Real.locate := locate
   |})
→ ∏ r : Dedekind.Real.Real, P r
```

### Dedekind.Real.Real_ind

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ P : Dedekind.Real.Real → Prop,
(∏ (lower : Subset RationalScale.Q) (has_lower : Dedekind.inhabited lower)
 (has_bound : Dedekind.bounded lower) (down : Dedekind.downward lower)
 (round : Dedekind.rounded lower) (locate : Dedekind.located lower),
 P
   {|
     Dedekind.Real.lower := lower;
     Dedekind.Real.has_lower := has_lower;
     Dedekind.Real.has_bound := has_bound;
     Dedekind.Real.down := down;
     Dedekind.Real.round := round;
     Dedekind.Real.locate := locate
   |})
→ ∏ r : Dedekind.Real.Real, P r
```

### Dedekind.Real.Real_rec

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ P : Dedekind.Real.Real → Set,
(∏ (lower : Subset RationalScale.Q) (has_lower : Dedekind.inhabited lower)
 (has_bound : Dedekind.bounded lower) (down : Dedekind.downward lower)
 (round : Dedekind.rounded lower) (locate : Dedekind.located lower),
 P
   {|
     Dedekind.Real.lower := lower;
     Dedekind.Real.has_lower := has_lower;
     Dedekind.Real.has_bound := has_bound;
     Dedekind.Real.down := down;
     Dedekind.Real.round := round;
     Dedekind.Real.locate := locate
   |})
→ ∏ r : Dedekind.Real.Real, P r
```

### Dedekind.Real.Real_sind

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ P : Dedekind.Real.Real → SProp,
(∏ (lower : Subset RationalScale.Q) (has_lower : Dedekind.inhabited lower)
 (has_bound : Dedekind.bounded lower) (down : Dedekind.downward lower)
 (round : Dedekind.rounded lower) (locate : Dedekind.located lower),
 P
   {|
     Dedekind.Real.lower := lower;
     Dedekind.Real.has_lower := has_lower;
     Dedekind.Real.has_bound := has_bound;
     Dedekind.Real.down := down;
     Dedekind.Real.round := round;
     Dedekind.Real.locate := locate
   |})
→ ∏ r : Dedekind.Real.Real, P r
```

### Dedekind.Real.lower

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
Dedekind.Real.Real → Subset RationalScale.Q
```

### Dedekind.Real.has_lower

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.inhabited (Dedekind.Real.lower r)
```

### Dedekind.Real.has_bound

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.bounded (Dedekind.Real.lower r)
```

### Dedekind.Real.down

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.downward (Dedekind.Real.lower r)
```

### Dedekind.Real.round

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.rounded (Dedekind.Real.lower r)
```

### Dedekind.Real.locate

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.located (Dedekind.Real.lower r)
```

### Dedekind.Real.lower_pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
Subset RationalScale.Q → Type
```

### Dedekind.Real.has_lower_pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.inhabited lower → Type
```

### Dedekind.Real.has_bound_pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.bounded lower → Type
```

### Dedekind.Real.down_pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.downward lower → Type
```

### Dedekind.Real.round_pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.rounded lower → Type
```

### Dedekind.Real.pred

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.located lower → Type
```
