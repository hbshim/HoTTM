# 8 Metric spaces

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← General topology](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md)

## 8.1 Balls and entourages

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#81-balls-and-entourages)

[`Pseudometric.Pseudometric`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L81) Distinct points can have distance zero.

[`Metric.Metric`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L96) A pseudometric in which zero distance implies equality.

[`metric_ball_open`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L154) Leave enough radius for a ball around each interior point.

[`metric_uniform_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L213) Entourages of small distance give the same topology as balls.

[`metric_first_countable`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L69) Dyadic radii give a countable local base.

## 8.2 Continuity and rates

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#82-continuity-and-rates)

[`metric_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L34) The pointwise $\varepsilon,\delta$ condition is topological continuity.

[`uniform_modulus`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L55) Choose an input radius for every output radius, uniformly in the point.

[`compose_moduli`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L78) For a composite, feed the tolerance through the second modulus and then the first.

[`metric_rate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L168) Keep a tail threshold for each requested accuracy.

[`isometry_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L205) A distance-preserving equivalence of pseudometric spaces is a homeomorphism.

[`isometry_space_eq`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L216) An isometric equivalence identifies the bundled metric spaces.

## 8.3 Three notions of completeness

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#83-three-notions-of-completeness)

[`metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L130) Every Cauchy sequence has a limit, expressed by mere existence.

[`metric_complete_nets`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L146) Uniform filter completeness is equivalent to convergence of all Cauchy nets.

[`complete_metric_sequences`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L134) Filter completeness implies sequential completeness via nets indexed by the naturals.

[`metric_samples`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L94) Choose centers $p_n$ so the ball of dyadic radius about $p_n$ belongs to the filter.

[`samples_cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L98) These centers form a Cauchy sequence.

[`metric_completeness`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L125) For the converse, add mere existence of such a sequence of centers for each Cauchy filter.

[`closed_metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSubspaces.v#L44) Closed subspaces inherit sequential completeness.

## 8.4 The real line

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#84-the-real-line)

[`RealDistance.absolute`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v#L20) Restrict the complex norm to real scalars.

[`real_distance`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v#L91) Apply that absolute value to the difference.

[`real_metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v#L173) The real metric is sequentially complete.

[`real_metric_error`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v#L178) A closed tail estimate from $N$ gives $d(x_i,x)\le\varepsilon$ for every $i\ge N$. Use a smaller tolerance for an open ball.

Compare [the cut estimate](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#65-limits-of-real-sequences) and [uniform spaces](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#75-uniformity-and-function-spaces).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md)
