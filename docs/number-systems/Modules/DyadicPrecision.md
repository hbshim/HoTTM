# DyadicPrecision

[Certified bisection of the interval from 1 to 2](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v)

```text
Require Import HoTTM.Mathematics.Analysis.DyadicPrecision.
```

## Definitions and results

### DyadicPrecision.error_positive

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L10) · definition

```text
∏ n : ℕ, RationalOrder.positive (SqrtTwo.error n)
```

### DyadicPrecision.decrease

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L15) · definition

```text
∏ n : ℕ, (SqrtTwo.error (Nat.succ n) < SqrtTwo.error n)%Q
```

### DyadicPrecision.move

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L18) · definition

```text
∏ (a : ℚ) {x y : ℚ}, (x ≤ y)%Q → (a + x ≤ a + y)%Q
```

### DyadicPrecision.spent

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L22) · definition

```text
ℚ → ℕ → ℚ
```

### DyadicPrecision.budget

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L23) · definition

```text
∏ (e : ℚ) (n : ℕ),
(e ≤ SqrtTwo.error n)%Q
→ (DyadicPrecision.spent e n + SqrtTwo.error n ≤ Rational.one)%Q
```

### DyadicPrecision.small

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L35) · definition

```text
∏ e : Precision.Precision, exists_merely (λ n : ℕ ↦ (SqrtTwo.error n < e.1)%Q)
```

### DyadicPrecision.first

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L42) · definition

```text
∏ e : Precision.Precision,
∑ i : ℕ, first_witness (HProp.carrier ∘ (λ n : ℕ ↦ (SqrtTwo.error n < e.1)%Q)) i
```

### DyadicPrecision.index

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L44) · definition

```text
Precision.Precision → ℕ
```

### DyadicPrecision.thin

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L45) · definition

```text
∏ e : Precision.Precision,
(SqrtTwo.upper (DyadicPrecision.index e) <
 SqrtTwo.lower (DyadicPrecision.index e) + e.1)%Q
```

### DyadicPrecision.included

[Line 53](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L53) · definition

```text
∏ i j : ℕ,
(i ≤ j)%nat
→ (SqrtTwo.lower i ≤ SqrtTwo.lower j)%Q × (SqrtTwo.upper j ≤ SqrtTwo.upper i)%Q
```

### DyadicPrecision.coherent

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v#L63) · definition

```text
∏ i j : ℕ, (SqrtTwo.lower i ≤ SqrtTwo.upper j)%Q
```
