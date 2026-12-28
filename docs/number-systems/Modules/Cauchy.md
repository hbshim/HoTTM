# Cauchy

[A Cauchy name and the real it represents](../Cauchy.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Cauchy.v)

```text
Require Import HoTTM.Mathematics.Analysis.Cauchy.
```

## Definitions and results

### Cauchy.narrow

[Line 16](../../../Mathematics/Analysis/Cauchy.v#L16) · definition

```text
RationalScale.Q → RationalScale.Q → RationalScale.E → HProp
```

### Cauchy.bounds

[Line 23](../../../Mathematics/Analysis/Cauchy.v#L23) · definition

```text
Cauchy.Approximation.Approximation → Subset RationalScale.Q
```

### Cauchy.realized

[Line 25](../../../Mathematics/Analysis/Cauchy.v#L25) · definition

```text
Subset RationalScale.Q → HProp
```

### Cauchy.limit

[Line 30](../../../Mathematics/Analysis/Cauchy.v#L30) · definition

```text
Cauchy.Approximation.Approximation → Cauchy.Real.Real
```

### Cauchy.le

[Line 33](../../../Mathematics/Analysis/Cauchy.v#L33) · definition

```text
Cauchy.Real.Real → Cauchy.Real.Real → HProp
```

### Cauchy.lt

[Line 34](../../../Mathematics/Analysis/Cauchy.v#L34) · definition

```text
Cauchy.Real.Real → Cauchy.Real.Real → HProp
```

### Cauchy.ext

[Line 36](../../../Mathematics/Analysis/Cauchy.v#L36) · definition

```text
∏ x y : Cauchy.Real.Real, Cauchy.Real.lower x = Cauchy.Real.lower y → x = y
```

### Cauchy.carrier_set

[Line 41](../../../Mathematics/Analysis/Cauchy.v#L41) · definition

```text
is_set Cauchy.Real.Real
```

### Cauchy.constant

[Line 47](../../../Mathematics/Analysis/Cauchy.v#L47) · definition

```text
RationalScale.Q → Cauchy.Approximation.Approximation
```

### Cauchy.rational

[Line 50](../../../Mathematics/Analysis/Cauchy.v#L50) · definition

```text
RationalScale.Q → Cauchy.Real.Real
```

### Cauchy.lower_intro

[Line 51](../../../Mathematics/Analysis/Cauchy.v#L51) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (e : RationalScale.E)
(q : RationalScale.Q),
RationalScale.lt q (Cauchy.Approximation.lower a e) → Cauchy.bounds a q
```

### Cauchy.upper_excludes

[Line 54](../../../Mathematics/Analysis/Cauchy.v#L54) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (j : RationalScale.E),
Cauchy.bounds a (Cauchy.Approximation.upper a j) → 0
```

### Cauchy.lower_bound

[Line 60](../../../Mathematics/Analysis/Cauchy.v#L60) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (e : RationalScale.E),
Cauchy.le (Cauchy.rational (Cauchy.Approximation.lower a e)) (Cauchy.limit a)
```

### Cauchy.upper_bound

[Line 66](../../../Mathematics/Analysis/Cauchy.v#L66) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (e : RationalScale.E),
Cauchy.le (Cauchy.limit a) (Cauchy.rational (Cauchy.Approximation.upper a e))
```

## Structures and generated fields

### Cauchy.Approximation.Approximation

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · inductive

```text
Type
```

### Cauchy.Approximation.Build_Approximation

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · constructor

```text
∏ lower upper : RationalScale.E → RationalScale.Q,
(∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j))
→ (∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e)
  → Cauchy.Approximation.Approximation
```

### Cauchy.Approximation.Approximation_rect

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ P : Cauchy.Approximation.Approximation → Type,
(∏ (lower upper : RationalScale.E → RationalScale.Q)
 (coherent : ∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j))
 (thin : ∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e),
 P
   {|
     Cauchy.Approximation.lower := lower;
     Cauchy.Approximation.upper := upper;
     Cauchy.Approximation.coherent := coherent;
     Cauchy.Approximation.thin := thin
   |})
→ ∏ a : Cauchy.Approximation.Approximation, P a
```

### Cauchy.Approximation.Approximation_ind

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ P : Cauchy.Approximation.Approximation → Prop,
(∏ (lower upper : RationalScale.E → RationalScale.Q)
 (coherent : ∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j))
 (thin : ∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e),
 P
   {|
     Cauchy.Approximation.lower := lower;
     Cauchy.Approximation.upper := upper;
     Cauchy.Approximation.coherent := coherent;
     Cauchy.Approximation.thin := thin
   |})
→ ∏ a : Cauchy.Approximation.Approximation, P a
```

### Cauchy.Approximation.Approximation_rec

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ P : Cauchy.Approximation.Approximation → Set,
(∏ (lower upper : RationalScale.E → RationalScale.Q)
 (coherent : ∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j))
 (thin : ∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e),
 P
   {|
     Cauchy.Approximation.lower := lower;
     Cauchy.Approximation.upper := upper;
     Cauchy.Approximation.coherent := coherent;
     Cauchy.Approximation.thin := thin
   |})
→ ∏ a : Cauchy.Approximation.Approximation, P a
```

### Cauchy.Approximation.Approximation_sind

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ P : Cauchy.Approximation.Approximation → SProp,
(∏ (lower upper : RationalScale.E → RationalScale.Q)
 (coherent : ∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j))
 (thin : ∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e),
 P
   {|
     Cauchy.Approximation.lower := lower;
     Cauchy.Approximation.upper := upper;
     Cauchy.Approximation.coherent := coherent;
     Cauchy.Approximation.thin := thin
   |})
→ ∏ a : Cauchy.Approximation.Approximation, P a
```

### Cauchy.Approximation.lower

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
Cauchy.Approximation.Approximation → RationalScale.E → RationalScale.Q
```

### Cauchy.Approximation.upper

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
Cauchy.Approximation.Approximation → RationalScale.E → RationalScale.Q
```

### Cauchy.Approximation.coherent

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (i j : RationalScale.E),
RationalScale.le (Cauchy.Approximation.lower a i) (Cauchy.Approximation.upper a j)
```

### Cauchy.Approximation.thin

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (e : RationalScale.E),
Cauchy.narrow (Cauchy.Approximation.lower a e) (Cauchy.Approximation.upper a e) e
```

### Cauchy.Approximation.lower_pred

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
(RationalScale.E → RationalScale.Q) → Type
```

### Cauchy.Approximation.upper_pred

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
(RationalScale.E → RationalScale.Q) → Type
```

### Cauchy.Approximation.coherent_pred

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ lower upper : RationalScale.E → RationalScale.Q,
(∏ i j : RationalScale.E, RationalScale.le (lower i) (upper j)) → Type
```

### Cauchy.Approximation.pred

[Line 17](../../../Mathematics/Analysis/Cauchy.v#L17) · definition

```text
∏ lower upper : RationalScale.E → RationalScale.Q,
(∏ e : RationalScale.E, Cauchy.narrow (lower e) (upper e) e) → Type
```

### Cauchy.Real.Real

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · inductive

```text
Type
```

### Cauchy.Real.Build_Real

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · constructor

```text
∏ lower : Subset RationalScale.Q, Cauchy.realized lower → Cauchy.Real.Real
```

### Cauchy.Real.Real_rect

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
∏ P : Cauchy.Real.Real → Type,
(∏ (lower : Subset RationalScale.Q) (witness : Cauchy.realized lower),
 P {| Cauchy.Real.lower := lower; Cauchy.Real.witness := witness |})
→ ∏ r : Cauchy.Real.Real, P r
```

### Cauchy.Real.Real_ind

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
∏ P : Cauchy.Real.Real → Prop,
(∏ (lower : Subset RationalScale.Q) (witness : Cauchy.realized lower),
 P {| Cauchy.Real.lower := lower; Cauchy.Real.witness := witness |})
→ ∏ r : Cauchy.Real.Real, P r
```

### Cauchy.Real.Real_rec

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
∏ P : Cauchy.Real.Real → Set,
(∏ (lower : Subset RationalScale.Q) (witness : Cauchy.realized lower),
 P {| Cauchy.Real.lower := lower; Cauchy.Real.witness := witness |})
→ ∏ r : Cauchy.Real.Real, P r
```

### Cauchy.Real.Real_sind

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
∏ P : Cauchy.Real.Real → SProp,
(∏ (lower : Subset RationalScale.Q) (witness : Cauchy.realized lower),
 P {| Cauchy.Real.lower := lower; Cauchy.Real.witness := witness |})
→ ∏ r : Cauchy.Real.Real, P r
```

### Cauchy.Real.lower

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
Cauchy.Real.Real → Subset RationalScale.Q
```

### Cauchy.Real.witness

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
∏ r : Cauchy.Real.Real, Cauchy.realized (Cauchy.Real.lower r)
```

### Cauchy.Real.lower_pred

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
Subset RationalScale.Q → Type
```

### Cauchy.Real.pred

[Line 26](../../../Mathematics/Analysis/Cauchy.v#L26) · definition

```text
Subset RationalScale.Q → Type
```
