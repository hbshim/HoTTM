# Dedekind

[A real number from its lower rationals](../Cuts.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Dedekind.v)

```text
Require Import HoTTM.Mathematics.Analysis.Dedekind.
```

## Definitions and results

### Dedekind.upper_side

[Line 15](../../../Mathematics/Analysis/Dedekind.v#L15) · definition

```text
Subset RationalScale.Q → RationalScale.Q → HProp
```

### Dedekind.inhabited

[Line 17](../../../Mathematics/Analysis/Dedekind.v#L17) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.bounded

[Line 18](../../../Mathematics/Analysis/Dedekind.v#L18) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.downward

[Line 19](../../../Mathematics/Analysis/Dedekind.v#L19) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.rounded

[Line 22](../../../Mathematics/Analysis/Dedekind.v#L22) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.located

[Line 24](../../../Mathematics/Analysis/Dedekind.v#L24) · definition

```text
Subset RationalScale.Q → HProp
```

### Dedekind.upper

[Line 36](../../../Mathematics/Analysis/Dedekind.v#L36) · definition

```text
Dedekind.Real.Real → RationalScale.Q → HProp
```

### Dedekind.le

[Line 37](../../../Mathematics/Analysis/Dedekind.v#L37) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → HProp
```

### Dedekind.lt

[Line 38](../../../Mathematics/Analysis/Dedekind.v#L38) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → HProp
```

### Dedekind.ext

[Line 39](../../../Mathematics/Analysis/Dedekind.v#L39) · definition

```text
∏ x y : Dedekind.Real.Real, Dedekind.le x y → Dedekind.le y x → x = y
```

### Dedekind.carrier_set

[Line 50](../../../Mathematics/Analysis/Dedekind.v#L50) · definition

```text
is_set Dedekind.Real.Real
```

### Dedekind.upper_intro

[Line 56](../../../Mathematics/Analysis/Dedekind.v#L56) · definition

```text
∏ {L : Subset RationalScale.Q} {q r : RationalScale.Q},
RationalScale.lt r q → (L r → 0) → Dedekind.upper_side L q
```

### Dedekind.upper_inhabited

[Line 58](../../../Mathematics/Analysis/Dedekind.v#L58) · definition

```text
∏ x : Dedekind.Real.Real, Dedekind.inhabited (Dedekind.upper x)
```

### Dedekind.upper_rounded

[Line 64](../../../Mathematics/Analysis/Dedekind.v#L64) · definition

```text
∏ (x : Dedekind.Real.Real) (q : RationalScale.Q),
Dedekind.upper x q
→ exists_merely
    (λ r : Scale.ring RationalScale.line
     ↦ RationalScale.lt r q × Dedekind.upper x r)
```

### Dedekind.separated

[Line 71](../../../Mathematics/Analysis/Dedekind.v#L71) · definition

```text
∏ (x : Dedekind.Real.Real) (p q : RationalScale.Q),
Dedekind.Real.lower x p → Dedekind.upper x q → RationalScale.lt p q
```

### Dedekind.rational

[Line 76](../../../Mathematics/Analysis/Dedekind.v#L76) · definition

```text
RationalScale.Q → Dedekind.Real.Real
```

### Dedekind.rational_order

[Line 89](../../../Mathematics/Analysis/Dedekind.v#L89) · definition

```text
∏ a b : RationalScale.Q,
Dedekind.le (Dedekind.rational a) (Dedekind.rational b) ↔ RationalScale.le a b
```

### Dedekind.rational_injective

[Line 95](../../../Mathematics/Analysis/Dedekind.v#L95) · definition

```text
∏ a b : RationalScale.Q, Dedekind.rational a = Dedekind.rational b → a = b
```

### Dedekind.union

[Line 104](../../../Mathematics/Analysis/Dedekind.v#L104) · definition

```text
∏ {I : Type}, (I → Dedekind.Real.Real) → Subset RationalScale.Q
```

### Dedekind.upper_bound

[Line 105](../../../Mathematics/Analysis/Dedekind.v#L105) · definition

```text
∏ {I : Type}, (I → Dedekind.Real.Real) → Dedekind.Real.Real → Type
```

### Dedekind.supremum

[Line 106](../../../Mathematics/Analysis/Dedekind.v#L106) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real),
PropTrunc I
→ ∏ b : Dedekind.Real.Real,
  Dedekind.upper_bound x b
  → Dedekind.located (Dedekind.union x) → Dedekind.Real.Real
```

### Dedekind.least

[Line 125](../../../Mathematics/Analysis/Dedekind.v#L125) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real) (nonempty : PropTrunc I)
(b : Dedekind.Real.Real) (bound : Dedekind.upper_bound x b)
(loc : Dedekind.located (Dedekind.union x)),
let s := Dedekind.supremum x nonempty b bound loc in
Dedekind.upper_bound x s
× (∏ z : Dedekind.Real.Real, Dedekind.upper_bound x z → Dedekind.le s z)
```

### Dedekind.classical_location

[Line 131](../../../Mathematics/Analysis/Dedekind.v#L131) · definition

```text
∏ {I : Type} (x : I → Dedekind.Real.Real), Dedekind.located (Dedekind.union x)
```

## Structures and generated fields

### Dedekind.Real.Real

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · inductive

```text
Type
```

### Dedekind.Real.Build_Real

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · constructor

```text
∏ lower : Subset RationalScale.Q,
Dedekind.inhabited lower
→ Dedekind.bounded lower
  → Dedekind.downward lower
    → Dedekind.rounded lower → Dedekind.located lower → Dedekind.Real.Real
```

### Dedekind.Real.Real_rect

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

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

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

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

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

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

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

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

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
Dedekind.Real.Real → Subset RationalScale.Q
```

### Dedekind.Real.has_lower

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.inhabited (Dedekind.Real.lower r)
```

### Dedekind.Real.has_bound

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.bounded (Dedekind.Real.lower r)
```

### Dedekind.Real.down

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.downward (Dedekind.Real.lower r)
```

### Dedekind.Real.round

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.rounded (Dedekind.Real.lower r)
```

### Dedekind.Real.locate

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ r : Dedekind.Real.Real, Dedekind.located (Dedekind.Real.lower r)
```

### Dedekind.Real.lower_pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
Subset RationalScale.Q → Type
```

### Dedekind.Real.has_lower_pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.inhabited lower → Type
```

### Dedekind.Real.has_bound_pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.bounded lower → Type
```

### Dedekind.Real.down_pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.downward lower → Type
```

### Dedekind.Real.round_pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.rounded lower → Type
```

### Dedekind.Real.pred

[Line 28](../../../Mathematics/Analysis/Dedekind.v#L28) · definition

```text
∏ lower : Subset RationalScale.Q, Dedekind.located lower → Type
```
