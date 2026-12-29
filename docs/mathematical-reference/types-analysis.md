# 6 Real analysis · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Number systems](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md) · [General topology →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md)

## 6.1 Cuts

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#61-cuts)

[`Dedekind.Real.Real`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) A rounded, inhabited, bounded lower set with locatedness.

```text
Dedekind.Real.Real :
  Type
```

[`Dedekind.ext`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L41) The lower set determines the real.

```text
Dedekind.ext :
  ∏ x y : Dedekind.Real.Real, Dedekind.le x y → Dedekind.le y x → x = y
```

[`RealOrder.lower_inclusion`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L49) If $y<x$ is impossible, the lower cut of $x$ lies inside that of $y$. Round first, then use locatedness.

```text
RealOrder.lower_inclusion :
  ∏ x y : D, (Dedekind.lt y x → 0) → Dedekind.le x y
```

[`Dedekind.supremum`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L109) Union of lower sets for an inhabited bounded family, given locatedness of the union.

```text
Dedekind.supremum :
  ∏ {I : Type} (x : I → Dedekind.Real.Real),
  PropTrunc I
  → ∏ b : Dedekind.Real.Real,
    Dedekind.upper_bound x b
    → Dedekind.located (Dedekind.union x) → Dedekind.Real.Real
```

[`Dedekind.classical_location`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L135) Excluded middle supplies locatedness for a cut.

```text
Dedekind.classical_location :
  ∏ {I : Type} (x : I → Dedekind.Real.Real), Dedekind.located (Dedekind.union x)
```

## 6.2 The second real line

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#62-the-second-real-line)

[`Cauchy.Approximation.Approximation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Cauchy.v#L18) Rational bounds at every precision.

```text
Cauchy.Approximation.Approximation :
  Type
```

[`Cauchy.limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Cauchy.v#L32) Forget the particular name and keep its real value.

```text
Cauchy.limit :
  Cauchy.Approximation.Approximation → Cauchy.Real.Real
```

[`RealComparison.compare`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L39) Read a Cauchy real as a Dedekind cut.

```text
RealComparison.compare :
  Cauchy.Real.Real → Dedekind.Real.Real
```

[`RealComparison.injective`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L65) Equality of cuts detects equality of Cauchy reals.

```text
RealComparison.injective :
  ∏ x y : Cauchy.Real.Real,
  RealComparison.compare x = RealComparison.compare y → x = y
```

[`RealComparison.inverse`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L116) Mere existence of a family of brackets suffices to return a Cauchy real.

```text
RealComparison.inverse :
  ∏ x : Dedekind.Real.Real, PropTrunc (RealComparison.supplies x) → Cauchy.Real.Real
```

## 6.3 Locators and the inverse

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#63-locators-and-the-inverse)

[`Locator`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L16) For $p<q$, choose $p<x$ or $x<q$. Both can hold.

```text
Locator :
  Dedekind.Real.Real → Type
```

[`LocatorSearch.brackets`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L86) From a lower witness, search for the first successful grid point at each precision. The family exists merely.

```text
LocatorSearch.brackets :
  ∏ x : Dedekind.Real.Real, Locator x → PropTrunc (RealComparison.supplies x)
```

[`Locators.classical`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L53) Excluded middle chooses branches for an arbitrary cut.

```text
Locators.classical :
  ∏ x : Dedekind.Real.Real, Locator x
```

[`LocatorSearch.comparison`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L95) The two real lines are equivalent, with no additional countable choice axiom.

```text
LocatorSearch.comparison :
  Cauchy.Real.Real ≃ Dedekind.Real.Real
```

[`LocatorSearch.real_lines_equal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L97) Univalence turns this equivalence into equality.

```text
LocatorSearch.real_lines_equal :
  Cauchy.Real.Real = Dedekind.Real.Real
```

[`CauchyField.transport_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L53) Multiplication travels across the identification.

```text
CauchyField.transport_mul :
  transport (λ T : Type ↦ T → T → T) CauchyField.identification CauchyField.mul =
  RealRing.mul
```

[`CauchyField.transport_add`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L50) Addition transports along the identification of the two real lines.

```text
CauchyField.transport_add :
  transport (λ T : Type ↦ T → T → T) CauchyField.identification CauchyField.add =
  CutAddition.add
```

[`CauchyField.transport_rational`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L62) The two rational embeddings agree after transport.

```text
CauchyField.transport_rational :
  ∏ q : RationalScale.Q,
  transport (id Type) CauchyField.identification (Cauchy.rational q) =
  Dedekind.rational q
```

[`CauchyField.transport_le`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L66) Transporting the weak order gives the cut order.

```text
CauchyField.transport_le :
  transport (λ T : Type ↦ T → T → HProp) CauchyField.identification Cauchy.le =
  Dedekind.le
```

[`CauchyField.transport_lt`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L70) The strict orders agree under the same identification.

```text
CauchyField.transport_lt :
  transport (λ T : Type ↦ T → T → HProp) CauchyField.identification Cauchy.lt =
  Dedekind.lt
```

## 6.4 Roots and approximation

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Roots.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#64-roots-and-approximation)

[`RealRoot.square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L58) For $x\ge0$, $(\sqrt x)^2=x$.

```text
RealRoot.square :
  ∏ x : D,
  PositiveProduct.nonnegative x
  → RealRing.mul (RealRoot.sqrt x) (RealRoot.sqrt x) = x
```

[`RealRoot.of_square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L76) For $x\ge 0$, $\sqrt{x^2}=x$.

```text
RealRoot.of_square :
  ∏ x : D, PositiveProduct.nonnegative x → RealRoot.sqrt (RealRing.mul x x) = x
```

[`SquareRootTwo.locator`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L73) The executable choice for $\sqrt2$. On the gap $(1,2)$ it picks $\sqrt2<2$.

```text
SquareRootTwo.locator :
  Locator SquareRootTwo.dedekind
```

[`SquareRootTwo.comparison`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L64) The Cauchy name and the cut specify the same real.

```text
SquareRootTwo.comparison :
  RealComparison.compare SquareRootTwo.cauchy = SquareRootTwo.dedekind
```

[`BisectionValue.square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/BisectionValue.v#L44) The real determined by the nested bisection intervals squares to $2$.

```text
BisectionValue.square :
  RealRing.mul SquareRootTwo.dedekind SquareRootTwo.dedekind = incl SquareRootTwo.two
```

## 6.5 Limits of real sequences

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Completeness.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#65-limits-of-real-sequences)

[`RealLimits.tail`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L20) Pairwise $\varepsilon$-bound from $N$ onward.

```text
RealLimits.tail :
  (ℕ → Dedekind.Real.Real) → RationalScale.E → ℕ → Type
```

[`RealLimits.cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L23) A tail exists for every $\varepsilon$, with no chosen rate.

```text
RealLimits.cauchy :
  (ℕ → Dedekind.Real.Real) → Type
```

[`RealLimits.limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L57) Eventual lower bounds with room to spare form the cut.

```text
RealLimits.limit :
  ∏ f : ℕ → Dedekind.Real.Real, RealLimits.cauchy f → Dedekind.Real.Real
```

[`RealLimits.error`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L86) The same $N$ and $\varepsilon$ work against the limit.

```text
RealLimits.error :
  ∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f) {e : RationalScale.E}
  {n : ℕ},
  RealLimits.tail f e n
  → ∏ i : ℕ, (n ≤ i)%nat → RealLimits.close_at e (f i) (RealLimits.limit f c)
```

[`RealLimits.complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L89) Every Cauchy sequence converges to its limit cut.

```text
RealLimits.complete :
  ∏ (f : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy f),
  RealLimits.converges f (RealLimits.limit f c)
```

[`RealLimits.unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L107) Two limits of a real sequence coincide.

```text
RealLimits.unique :
  ∏ (f : ℕ → Dedekind.Real.Real) (x y : Dedekind.Real.Real),
  RealLimits.converges f x → RealLimits.converges f y → x = y
```

See [the metric form of the estimate](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#84-the-real-line) and [real-valued norms](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#55-real-valued-norms).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md)
