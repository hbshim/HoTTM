# Completeness

[From a Cauchy tail to a limit](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Completeness.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v)

```text
Require Import HoTTM.Mathematics.Analysis.Completeness.
```

## Definitions and results

### RealLimits.self

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L14) · definition

```text
∏ n : ℕ, (n ≤ n)%nat
```

### RealLimits.left

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L15) · definition

```text
∏ n m : ℕ, (n ≤ n + m)%nat
```

### RealLimits.right

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L16) · definition

```text
∏ n m : ℕ, (m ≤ n + m)%nat
```

### RealLimits.within

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L17) · definition

```text
RationalScale.E → Dedekind.Real.Real → Dedekind.Real.Real → Type
```

### RealLimits.close_at

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L18) · definition

```text
RationalScale.E → Dedekind.Real.Real → Dedekind.Real.Real → Type
```

### RealLimits.tail

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L20) · definition

```text
(ℕ → Dedekind.Real.Real) → RationalScale.E → ℕ → Type
```

### RealLimits.cauchy

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L23) · definition

```text
(ℕ → Dedekind.Real.Real) → Type
```

### RealLimits.converges

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L24) · definition

```text
(ℕ → Dedekind.Real.Real) → Dedekind.Real.Real → Type
```

### RealLimits.separate

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L27) · definition

```text
∏ (p q : RationalScale.Q) (s : RationalScale.lt p q),
let e := LocatorSearch.quarter (RationalScale.between p q s) in
RationalScale.lt (RationalScale.shift (RationalScale.shift p e) e) q
```

### RealLimits.eventually

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L34) · definition

```text
(ℕ → Dedekind.Real.Real) → RationalScale.Q → Type
```

### RealLimits.lower

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L35) · definition

```text
(ℕ → Dedekind.Real.Real) → Subset RationalScale.Q
```

### RealLimits.intro

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L36) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {p q : RationalScale.Q},
RationalScale.lt p q → RealLimits.eventually f q → RealLimits.lower f p
```

### RealLimits.from_tail

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L38) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {n : ℕ} {e : RationalScale.E},
RealLimits.tail f e n
→ ∏ {i : ℕ},
  (n ≤ i)%nat
  → ∏ p : RationalScale.Q,
    Dedekind.Real.lower (f i) (RationalScale.shift p e) → RealLimits.lower f p
```

### RealLimits.to_tail

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L48) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) {n : ℕ} {e : RationalScale.E},
RealLimits.tail f e n
→ ∏ {i : ℕ},
  (n ≤ i)%nat
  → ∏ p : RationalScale.Q,
    RealLimits.lower f (RationalScale.shift p e) → Dedekind.Real.lower (f i) p
```

### RealLimits.limit

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L57) · definition

```text
∏ f : ℕ → Dedekind.Real.Real, RealLimits.cauchy f → Dedekind.Real.Real
```

### RealLimits.error

[Line 86](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L86) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f) {e : RationalScale.E}
{n : ℕ},
RealLimits.tail f e n
→ ∏ i : ℕ, (n ≤ i)%nat → RealLimits.close_at e (f i) (RealLimits.limit f c)
```

### RealLimits.complete

[Line 89](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L89) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f),
RealLimits.converges f (RealLimits.limit f c)
```

### RealLimits.limits_le

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L96) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (x y : Dedekind.Real.Real),
RealLimits.converges f x → RealLimits.converges f y → Dedekind.le x y
```

### RealLimits.unique

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L107) · definition

```text
∏ (f : ℕ → Dedekind.Real.Real) (x y : Dedekind.Real.Real),
RealLimits.converges f x → RealLimits.converges f y → x = y
```

### RealLimits.comparison_sequence

[Line 112](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L112) · definition

```text
(ℕ → Cauchy.Real.Real) → ℕ → Dedekind.Real.Real
```

### RealLimits.cauchy_limit

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L113) · definition

```text
∏ f : ℕ → Cauchy.Real.Real,
RealLimits.cauchy (RealLimits.comparison_sequence f) → Cauchy.Real.Real
```

### RealLimits.cauchy_complete

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L115) · definition

```text
∏ (f : ℕ → Cauchy.Real.Real)
(c : RealLimits.cauchy (RealLimits.comparison_sequence f)),
RealLimits.converges (RealLimits.comparison_sequence f)
  (RealComparison.compare (RealLimits.cauchy_limit f c))
```

## Notation in context

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L10) · `Local Notation D := Dedekind.Real.Real.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L11) · `Local Notation L := Dedekind.Real.lower.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L12) · `Local Notation C := Cauchy.Real.Real.`
