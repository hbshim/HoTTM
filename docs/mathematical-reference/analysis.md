# 6 Real analysis

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Number systems](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md) · [General topology →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md)

## 6.1 Cuts

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#61-cuts)

[`Dedekind.Real.Real`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L29) A rounded, inhabited, bounded lower set with locatedness.

[`Dedekind.ext`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L41) The lower set determines the real.

[`RealOrder.lower_inclusion`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v#L49) If $y<x$ is impossible, the lower cut of $x$ lies inside that of $y$. Round first, then use locatedness.

[`Dedekind.supremum`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L109) Union of lower sets for an inhabited bounded family, given locatedness of the union.

[`Dedekind.classical_location`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v#L135) Excluded middle supplies locatedness for a cut.

## 6.2 The second real line

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#62-the-second-real-line)

[`Cauchy.Approximation.Approximation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Cauchy.v#L18) Rational bounds at every precision.

[`Cauchy.limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Cauchy.v#L32) Forget the particular name and keep its real value.

[`RealComparison.compare`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L39) Read a Cauchy real as a Dedekind cut.

[`RealComparison.injective`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L65) Equality of cuts detects equality of Cauchy reals.

[`RealComparison.inverse`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v#L116) Mere existence of a family of brackets suffices to return a Cauchy real.

## 6.3 Locators and the inverse

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#63-locators-and-the-inverse)

[`Locator`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L16) For $p<q$, choose $p<x$ or $x<q$. Both can hold.

[`LocatorSearch.brackets`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L86) From a lower witness, search for the first successful grid point at each precision. The family exists merely.

[`Locators.classical`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L53) Excluded middle chooses branches for an arbitrary cut.

[`LocatorSearch.comparison`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L95) The two real lines are equivalent, with no additional countable choice axiom.

[`LocatorSearch.real_lines_equal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v#L97) Univalence turns this equivalence into equality.

[`CauchyField.transport_mul`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L53) Multiplication travels across the identification.

[`CauchyField.transport_add`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L50) Addition transports along the identification of the two real lines.

[`CauchyField.transport_rational`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L62) The two rational embeddings agree after transport.

[`CauchyField.transport_le`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L66) Transporting the weak order gives the cut order.

[`CauchyField.transport_lt`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v#L70) The strict orders agree under the same identification.

## 6.4 Roots and approximation

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Roots.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#64-roots-and-approximation)

[`RealRoot.square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L58) For $x\ge0$, $(\sqrt x)^2=x$.

[`RealRoot.of_square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v#L76) For $x\ge 0$, $\sqrt{x^2}=x$.

[`SquareRootTwo.locator`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L73) The executable choice for $\sqrt2$. On the gap $(1,2)$ it picks $\sqrt2<2$.

[`SquareRootTwo.comparison`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L64) The Cauchy name and the cut specify the same real.

[`BisectionValue.square`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/BisectionValue.v#L44) The real determined by the nested bisection intervals squares to $2$.

## 6.5 Limits of real sequences

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Completeness.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#65-limits-of-real-sequences)

[`RealLimits.tail`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L20) Pairwise $\varepsilon$-bound from $N$ onward.

[`RealLimits.cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L23) A tail exists for every $\varepsilon$, with no chosen rate.

[`RealLimits.limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L57) Eventual lower bounds with room to spare form the cut.

[`RealLimits.error`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L86) The same $N$ and $\varepsilon$ work against the limit.

[`RealLimits.complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L89) Every Cauchy sequence converges to its limit cut.

[`RealLimits.unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v#L107) Two limits of a real sequence coincide.

See [the metric form of the estimate](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#84-the-real-line) and [real-valued norms](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/numbers.md#55-real-valued-norms).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md)
