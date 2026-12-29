# LocatorSearch

[What a locator tells a program](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v)

```text
Require Import HoTTM.Mathematics.Analysis.LocatorSearch.
```

## Definitions and results

### LocatorSearch.Mesh.halve

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L14) · definition

```text
Precision.Precision → Precision.Precision
```

### LocatorSearch.Mesh.quarter

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L15) · definition

```text
Precision.Precision → Precision.Precision
```

### LocatorSearch.Mesh.bound

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L16) · definition

```text
∏ (x : ℚ) (e : Precision.Precision),
(x + (LocatorSearch.Mesh.quarter e).1 + (LocatorSearch.Mesh.quarter e).1 < x + e.1)%Q
```

### LocatorSearch.grid

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L29) · definition

```text
RationalScale.Q → RationalScale.E → ℕ → Scale.ring RationalScale.line
```

### LocatorSearch.quarter

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L30) · definition

```text
RationalScale.E → RationalScale.E
```

### LocatorSearch.bound

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L31) · definition

```text
∏ (x : RationalScale.Q) (e : RationalScale.E),
RationalScale.lt
  (RationalScale.shift (RationalScale.shift x (LocatorSearch.quarter e))
     (LocatorSearch.quarter e))
  (RationalScale.shift x e)
```

### LocatorSearch.beyond

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L33) · definition

```text
∏ (a b : RationalScale.Q) (e : RationalScale.E),
exists_merely (λ n : ℕ ↦ RationalScale.lt b (LocatorSearch.grid a e n))
```

### LocatorSearch.point

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L43) · definition

```text
RationalScale.Q → RationalScale.E → ℕ → Scale.ring RationalScale.line
```

### LocatorSearch.step

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L44) · definition

```text
∏ (a : RationalScale.Q) (e : RationalScale.E) (n : ℕ),
RationalScale.lt (LocatorSearch.point a e n) (LocatorSearch.point a e (Nat.succ n))
```

### LocatorSearch.query

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L45) · definition

```text
∏ x : Dedekind.Real.Real,
Locator x
→ ∏ (a : RationalScale.Q) (e : RationalScale.E) (n : ℕ),
  Dedekind.lt (Dedekind.rational (LocatorSearch.point a e n)) x +
  Dedekind.lt x (Dedekind.rational (LocatorSearch.point a e (Nat.succ n)))
```

### LocatorSearch.success

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L46) · definition

```text
∏ x : Dedekind.Real.Real, Locator x → RationalScale.Q → RationalScale.E → ℕ → HProp
```

### LocatorSearch.test

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L48) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E) (n : ℕ), decidable (LocatorSearch.success x loc a e n)
```

### LocatorSearch.right

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L49) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E) (n : ℕ),
LocatorSearch.success x loc a e n
→ Dedekind.upper x (LocatorSearch.point a e (Nat.succ n))
```

### LocatorSearch.left

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L55) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E) (n : ℕ),
(LocatorSearch.success x loc a e n → 0)
→ Dedekind.Real.lower x (LocatorSearch.point a e n)
```

### LocatorSearch.terminates

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L61) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E),
exists_merely (HProp.carrier ∘ LocatorSearch.success x loc a e)
```

### LocatorSearch.refine_with

[Line 69](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L69) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E),
Dedekind.Real.lower x a
→ exists_merely (HProp.carrier ∘ LocatorSearch.success x loc a e)
  → RealComparison.Interval.Interval (Dedekind.Real.lower x) (Dedekind.upper x) e
```

### LocatorSearch.refine_from

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L79) · definition

```text
∏ x : Dedekind.Real.Real,
Locator x
→ ∏ (a : RationalScale.Q) (e : RationalScale.E),
  Dedekind.Real.lower x a
  → RealComparison.Interval.Interval (Dedekind.Real.lower x) (Dedekind.upper x) e
```

### LocatorSearch.refine_before

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L82) · definition

```text
∏ (x : Dedekind.Real.Real) (loc : Locator x) (a : RationalScale.Q)
(e : RationalScale.E),
Dedekind.Real.lower x a
→ ∏ n : ℕ,
  LocatorSearch.success x loc a e n
  → RealComparison.Interval.Interval (Dedekind.Real.lower x) (Dedekind.upper x) e
```

### LocatorSearch.brackets

[Line 86](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L86) · definition

```text
∏ x : Dedekind.Real.Real, Locator x → PropTrunc (RealComparison.supplies x)
```

### LocatorSearch.classical_brackets

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L92) · definition

```text
∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x)
```

### LocatorSearch.to_cauchy

[Line 93](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L93) · definition

```text
Dedekind.Real.Real → Cauchy.Real.Real
```

### LocatorSearch.comparison

[Line 95](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L95) · definition

```text
Cauchy.Real.Real ≃ Dedekind.Real.Real
```

### LocatorSearch.real_lines_equal

[Line 97](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L97) · definition

```text
Cauchy.Real.Real = Dedekind.Real.Real
```

### LocatorSearch.transported_lower

[Line 98](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L98) · definition

```text
transport (λ T : Type ↦ T → Subset RationalScale.Q)
  (RealComparison.carrier_eq LocatorSearch.classical_brackets) Cauchy.Real.lower =
Dedekind.Real.lower
```

## Notation in context

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L41) · `Local Notation L := (Dedekind.Real.lower x).`

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L42) · `Local Notation U := (Dedekind.upper x).`
