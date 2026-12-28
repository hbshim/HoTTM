# RealComparison

[Comparing names and cuts](../Comparison.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/RealComparison.v)

```text
Require Import HoTTM.Mathematics.Analysis.RealComparison.
```

## Definitions and results

### RealComparison.decide

[Line 19](../../../Mathematics/Analysis/RealComparison.v#L19) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (p q : Q),
p < q → Cauchy.bounds a p + Dedekind.upper_side (Cauchy.bounds a) q
```

### RealComparison.on_names

[Line 32](../../../Mathematics/Analysis/RealComparison.v#L32) · definition

```text
∏ (x : Cauchy.Real.Real) (P : Subset Q → HProp),
(∏ a : Cauchy.Approximation.Approximation, P (Cauchy.bounds a))
→ P (Cauchy.Real.lower x)
```

### RealComparison.compare

[Line 38](../../../Mathematics/Analysis/RealComparison.v#L38) · definition

```text
Cauchy.Real.Real → Dedekind.Real.Real
```

### RealComparison.locator

[Line 57](../../../Mathematics/Analysis/RealComparison.v#L57) · definition

```text
∏ a : Cauchy.Approximation.Approximation,
Locator (RealComparison.compare (Cauchy.limit a))
```

### RealComparison.injective

[Line 63](../../../Mathematics/Analysis/RealComparison.v#L63) · definition

```text
∏ x y : Cauchy.Real.Real,
RealComparison.compare x = RealComparison.compare y → x = y
```

### RealComparison.embedding

[Line 65](../../../Mathematics/Analysis/RealComparison.v#L65) · definition

```text
truncated_map (trunc_index_S minus_two) RealComparison.compare
```

### RealComparison.rational

[Line 66](../../../Mathematics/Analysis/RealComparison.v#L66) · definition

```text
∏ q : Q, RealComparison.compare (Cauchy.rational q) = Dedekind.rational q
```

### RealComparison.order

[Line 72](../../../Mathematics/Analysis/RealComparison.v#L72) · definition

```text
∏ x y : Cauchy.Real.Real,
Cauchy.le x y = Dedekind.le (RealComparison.compare x) (RealComparison.compare y)
```

### RealComparison.strict

[Line 73](../../../Mathematics/Analysis/RealComparison.v#L73) · definition

```text
∏ x y : Cauchy.Real.Real,
Cauchy.lt x y = Dedekind.lt (RealComparison.compare x) (RealComparison.compare y)
```

### RealComparison.supplies

[Line 94](../../../Mathematics/Analysis/RealComparison.v#L94) · definition

```text
Dedekind.Real.Real → Type
```

### RealComparison.approximate

[Line 95](../../../Mathematics/Analysis/RealComparison.v#L95) · definition

```text
∏ x : Dedekind.Real.Real,
RealComparison.supplies x → Cauchy.Approximation.Approximation
```

### RealComparison.recovers

[Line 101](../../../Mathematics/Analysis/RealComparison.v#L101) · definition

```text
∏ (x : Dedekind.Real.Real) (b : RealComparison.supplies x),
Cauchy.bounds (RealComparison.approximate x b) = Dedekind.Real.lower x
```

### RealComparison.inverse

[Line 113](../../../Mathematics/Analysis/RealComparison.v#L113) · definition

```text
∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x) → Cauchy.Real.Real
```

### RealComparison.inverse_law

[Line 119](../../../Mathematics/Analysis/RealComparison.v#L119) · definition

```text
∏ (x : Dedekind.Real.Real) (h : PropTrunc (RealComparison.supplies x)),
RealComparison.compare (RealComparison.inverse x h) = x
```

### RealComparison.equivalence

[Line 121](../../../Mathematics/Analysis/RealComparison.v#L121) · definition

```text
(∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x))
→ Cauchy.Real.Real ≃ Dedekind.Real.Real
```

### RealComparison.carrier_eq

[Line 127](../../../Mathematics/Analysis/RealComparison.v#L127) · definition

```text
(∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x))
→ Cauchy.Real.Real = Dedekind.Real.Real
```

### RealComparison.lower_transport

[Line 128](../../../Mathematics/Analysis/RealComparison.v#L128) · definition

```text
∏ h : ∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x),
transport (λ T : Type ↦ T → Subset Q) (RealComparison.carrier_eq h)
  Cauchy.Real.lower =
Dedekind.Real.lower
```

## Structures and generated fields

### RealComparison.Interval.Interval

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · inductive

```text
Subset Q → Subset Q → E → Type
```

### RealComparison.Interval.Build_Interval

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · constructor

```text
∏ (F G : Subset Q) (e : E) (lower upper : Q),
F lower → G upper → upper < shift lower e → RealComparison.Interval.Interval F G e
```

### RealComparison.Interval.Interval_rect

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ (F G : Subset Q) (e : E) (P : RealComparison.Interval.Interval F G e → Type),
(∏ (lower upper : Q) (left : F lower) (right : G upper)
 (thin : upper < shift lower e),
 P
   {|
     RealComparison.Interval.lower := lower;
     RealComparison.Interval.upper := upper;
     RealComparison.Interval.left := left;
     RealComparison.Interval.right := right;
     RealComparison.Interval.thin := thin
   |})
→ ∏ i : RealComparison.Interval.Interval F G e, P i
```

### RealComparison.Interval.Interval_ind

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ (F G : Subset Q) (e : E) (P : RealComparison.Interval.Interval F G e → Prop),
(∏ (lower upper : Q) (left : F lower) (right : G upper)
 (thin : upper < shift lower e),
 P
   {|
     RealComparison.Interval.lower := lower;
     RealComparison.Interval.upper := upper;
     RealComparison.Interval.left := left;
     RealComparison.Interval.right := right;
     RealComparison.Interval.thin := thin
   |})
→ ∏ i : RealComparison.Interval.Interval F G e, P i
```

### RealComparison.Interval.Interval_rec

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ (F G : Subset Q) (e : E) (P : RealComparison.Interval.Interval F G e → Set),
(∏ (lower upper : Q) (left : F lower) (right : G upper)
 (thin : upper < shift lower e),
 P
   {|
     RealComparison.Interval.lower := lower;
     RealComparison.Interval.upper := upper;
     RealComparison.Interval.left := left;
     RealComparison.Interval.right := right;
     RealComparison.Interval.thin := thin
   |})
→ ∏ i : RealComparison.Interval.Interval F G e, P i
```

### RealComparison.Interval.Interval_sind

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ (F G : Subset Q) (e : E) (P : RealComparison.Interval.Interval F G e → SProp),
(∏ (lower upper : Q) (left : F lower) (right : G upper)
 (thin : upper < shift lower e),
 P
   {|
     RealComparison.Interval.lower := lower;
     RealComparison.Interval.upper := upper;
     RealComparison.Interval.left := left;
     RealComparison.Interval.right := right;
     RealComparison.Interval.thin := thin
   |})
→ ∏ i : RealComparison.Interval.Interval F G e, P i
```

### RealComparison.Interval.lower

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ {F G : Subset Q} {e : E}, RealComparison.Interval.Interval F G e → Q
```

### RealComparison.Interval.upper

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ {F G : Subset Q} {e : E}, RealComparison.Interval.Interval F G e → Q
```

### RealComparison.Interval.left

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ {F G : Subset Q} {e : E} (i : RealComparison.Interval.Interval F G e),
F (RealComparison.Interval.lower i)
```

### RealComparison.Interval.right

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ {F G : Subset Q} {e : E} (i : RealComparison.Interval.Interval F G e),
G (RealComparison.Interval.upper i)
```

### RealComparison.Interval.thin

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ {F G : Subset Q} {e : E} (i : RealComparison.Interval.Interval F G e),
RealComparison.Interval.upper i < shift (RealComparison.Interval.lower i) e
```

### RealComparison.Interval.lower_pred

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
Subset Q → Subset Q → E → Q → Type
```

### RealComparison.Interval.upper_pred

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
Subset Q → Subset Q → E → Q → Type
```

### RealComparison.Interval.left_pred

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
∏ F : Subset Q, Subset Q → E → ∏ lower : Q, F lower → Type
```

### RealComparison.Interval.right_pred

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
Subset Q → ∏ G : Subset Q, E → ∏ upper : Q, G upper → Type
```

### RealComparison.Interval.pred

[Line 88](../../../Mathematics/Analysis/RealComparison.v#L88) · definition

```text
Subset Q → Subset Q → ∏ (e : E) (lower upper : Q), upper < shift lower e → Type
```

## Notation in context

[Line 10](../../../Mathematics/Analysis/RealComparison.v#L10) · `Local Notation C := Cauchy.Real.Real.`

[Line 11](../../../Mathematics/Analysis/RealComparison.v#L11) · `Local Notation D := Dedekind.Real.Real.`

[Line 12](../../../Mathematics/Analysis/RealComparison.v#L12) · `Local Notation A := Cauchy.Approximation.Approximation.`

[Line 13](../../../Mathematics/Analysis/RealComparison.v#L13) · `Local Notation lo := Cauchy.Approximation.lower.`

[Line 14](../../../Mathematics/Analysis/RealComparison.v#L14) · `Local Notation hi := Cauchy.Approximation.upper.`

[Line 15](../../../Mathematics/Analysis/RealComparison.v#L15) · `Local Notation L := Cauchy.Real.lower.`

[Line 16](../../../Mathematics/Analysis/RealComparison.v#L16) · `Local Notation M := Dedekind.Real.lower.`

[Line 17](../../../Mathematics/Analysis/RealComparison.v#L17) · `Local Notation B := Cauchy.bounds.`
