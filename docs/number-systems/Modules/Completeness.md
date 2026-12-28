# Completeness

[From a Cauchy tail to a limit](../Completeness.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Completeness.v)

```text
Require Import HoTTM.Mathematics.Analysis.Completeness.
```

## Definitions and results

### RealLimits.self

[Line 14](../../../Mathematics/Analysis/Completeness.v#L14) · definition

```text
∏ n : ℕ, (n ≤ n)%nat
```

### RealLimits.left

[Line 15](../../../Mathematics/Analysis/Completeness.v#L15) · definition

```text
∏ n m : ℕ, (n ≤ n + m)%nat
```

### RealLimits.right

[Line 16](../../../Mathematics/Analysis/Completeness.v#L16) · definition

```text
∏ n m : ℕ, (m ≤ n + m)%nat
```

### RealLimits.within

[Line 17](../../../Mathematics/Analysis/Completeness.v#L17) · definition

```text
RationalScale.E → Dedekind.Real.Real → Dedekind.Real.Real → Type
```

### RealLimits.close_at

[Line 18](../../../Mathematics/Analysis/Completeness.v#L18) · definition

```text
RationalScale.E → Dedekind.Real.Real → Dedekind.Real.Real → Type
```

### RealLimits.tail

[Line 19](../../../Mathematics/Analysis/Completeness.v#L19) · definition

```text
(ℕ → Dedekind.Real.Real) → RationalScale.E → ℕ → Type
```

### RealLimits.cauchy

[Line 21](../../../Mathematics/Analysis/Completeness.v#L21) · definition

```text
(ℕ → Dedekind.Real.Real) → Type
```

### RealLimits.converges

[Line 22](../../../Mathematics/Analysis/Completeness.v#L22) · definition

```text
(ℕ → Dedekind.Real.Real) → Dedekind.Real.Real → Type
```

### RealLimits.separate

[Line 25](../../../Mathematics/Analysis/Completeness.v#L25) · definition

```text
∏ (p q : RationalScale.Q) (s : RationalScale.lt p q),
let e := LocatorSearch.quarter (RationalScale.between p q s) in
RationalScale.lt (RationalScale.shift (RationalScale.shift p e) e) q
```

### RealLimits.eventually

[Line 32](../../../Mathematics/Analysis/Completeness.v#L32) · definition

```text
(ℕ → Dedekind.Real.Real) → RationalScale.Q → Type
```

### RealLimits.lower

[Line 33](../../../Mathematics/Analysis/Completeness.v#L33) · definition

```text
(ℕ → Dedekind.Real.Real) → Subset RationalScale.Q
```

### RealLimits.intro

[Line 34](../../../Mathematics/Analysis/Completeness.v#L34) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {p q : RationalScale.Q},
RationalScale.lt p q → RealLimits.eventually f q → RealLimits.lower f p
```

### RealLimits.from_tail

[Line 36](../../../Mathematics/Analysis/Completeness.v#L36) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {n : ℕ} {e : RationalScale.E},
RealLimits.tail f e n
→ ∏ {i : ℕ},
  (n ≤ i)%nat
  → ∏ p : RationalScale.Q,
    Dedekind.Real.lower (f i) (RationalScale.shift p e) → RealLimits.lower f p
```

### RealLimits.to_tail

[Line 46](../../../Mathematics/Analysis/Completeness.v#L46) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {n : ℕ} {e : RationalScale.E},
RealLimits.tail f e n
→ ∏ {i : ℕ},
  (n ≤ i)%nat
  → ∏ p : RationalScale.Q,
    RealLimits.lower f (RationalScale.shift p e) → Dedekind.Real.lower (f i) p
```

### RealLimits.limit

[Line 54](../../../Mathematics/Analysis/Completeness.v#L54) · definition

```text
∏ f : ℕ → Dedekind.Real.Real, RealLimits.cauchy f → Dedekind.Real.Real
```

### RealLimits.error

[Line 82](../../../Mathematics/Analysis/Completeness.v#L82) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f) {e : RationalScale.E}
{n : ℕ},
RealLimits.tail f e n
→ ∏ i : ℕ, (n ≤ i)%nat → RealLimits.close_at e (f i) (RealLimits.limit f c)
```

### RealLimits.complete

[Line 84](../../../Mathematics/Analysis/Completeness.v#L84) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f),
RealLimits.converges f (RealLimits.limit f c)
```

### RealLimits.limits_le

[Line 91](../../../Mathematics/Analysis/Completeness.v#L91) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (x y : Dedekind.Real.Real),
RealLimits.converges f x → RealLimits.converges f y → Dedekind.le x y
```

### RealLimits.unique

[Line 101](../../../Mathematics/Analysis/Completeness.v#L101) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (x y : Dedekind.Real.Real),
RealLimits.converges f x → RealLimits.converges f y → x = y
```

### RealLimits.comparison_sequence

[Line 106](../../../Mathematics/Analysis/Completeness.v#L106) · definition

```text
(ℕ → Cauchy.Real.Real) → ℕ → Dedekind.Real.Real
```

### RealLimits.cauchy_limit

[Line 107](../../../Mathematics/Analysis/Completeness.v#L107) · definition

```text
∏ f : ℕ → Cauchy.Real.Real,
RealLimits.cauchy (RealLimits.comparison_sequence f) → Cauchy.Real.Real
```

### RealLimits.cauchy_complete

[Line 109](../../../Mathematics/Analysis/Completeness.v#L109) · definition

```text
∏ (f : ℕ → Cauchy.Real.Real)
(c : RealLimits.cauchy (RealLimits.comparison_sequence f)),
RealLimits.converges (RealLimits.comparison_sequence f)
  (RealComparison.compare (RealLimits.cauchy_limit f c))
```

## Notation in context

[Line 10](../../../Mathematics/Analysis/Completeness.v#L10) · `Local Notation D := Dedekind.Real.Real.`

[Line 11](../../../Mathematics/Analysis/Completeness.v#L11) · `Local Notation L := Dedekind.Real.lower.`

[Line 12](../../../Mathematics/Analysis/Completeness.v#L12) · `Local Notation C := Cauchy.Real.Real.`
