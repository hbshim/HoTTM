# 8 Metric spaces · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← General topology](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md)

## 8.1 Balls and entourages

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#81-balls-and-entourages)

[`Pseudometric.Pseudometric`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L81) Distinct points can have distance zero.

```text
Pseudometric.Pseudometric :
  Type → Type
```

[`Metric.Metric`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L96) A pseudometric in which zero distance implies equality.

```text
Metric.Metric :
  Type → Type
```

[`metric_ball_open`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L154) Leave enough radius for a ball around each interior point.

```text
metric_ball_open :
  ∏ {X : Type} (d : Pseudometric X) (x : X) (r : Radius),
  Topology.is_open (metric_topology d) (metric_ball d x r)
```

[`metric_uniform_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v#L213) Entourages of small distance give the same topology as balls.

```text
metric_uniform_topology :
  ∏ {X : Type} (d : Pseudometric X),
  metric_topology d = uniform_topology (metric_uniformity d)
```

[`metric_first_countable`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L69) Dyadic radii give a countable local base.

```text
metric_first_countable :
  ∏ {X : Type} (d : Pseudometric X), first_countable (metric_topology d)
```

## 8.2 Continuity and rates

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#82-continuity-and-rates)

[`metric_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L34) The pointwise $\varepsilon,\delta$ condition is topological continuity.

```text
metric_continuity :
  ∏ {X Y : Type} (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y),
  continuous (metric_topology d) (metric_topology e) f
  ↔ (∏ x : X, metric_continuous_at d e f x)
```

[`uniform_modulus`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L55) Choose an input radius for every output radius, uniformly in the point.

```text
uniform_modulus :
  ∏ {X Y : Type}, Pseudometric X → Pseudometric Y → (X → Y) → Type
```

[`compose_moduli`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L78) For a composite, feed the tolerance through the second modulus and then the first.

```text
compose_moduli :
  ∏ {X Y Z : Type} {d : Pseudometric X} {e : Pseudometric Y} {h : Pseudometric Z}
  {f : X → Y} {g : Y → Z},
  uniform_modulus d e f → uniform_modulus e h g → uniform_modulus d h (g ∘ f)
```

[`metric_rate`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L168) Keep a tail threshold for each requested accuracy.

```text
metric_rate :
  ∏ {X : Type}, Pseudometric X → (ℕ → X) → X → Type
```

[`isometry_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L205) A distance-preserving equivalence of pseudometric spaces is a homeomorphism.

```text
isometry_homeomorphism :
  ∏ {X Y : Type} {d : Pseudometric X} {e : Pseudometric Y} (f : X ≃ Y),
  isometry d e f → Homeomorphism (metric_topology d) (metric_topology e)
```

[`isometry_space_eq`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L216) An isometric equivalence identifies the bundled metric spaces.

```text
isometry_space_eq :
  ∏ (X Y : MetricSpace) (f : MetricSpace.carrier X ≃ MetricSpace.carrier Y),
  isometry (MetricSpace.metric X) (MetricSpace.metric Y) f
  → underlying_space X = underlying_space Y
```

## 8.3 Three notions of completeness

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#83-three-notions-of-completeness)

[`metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L130) Every Cauchy sequence has a limit, expressed by mere existence.

```text
metric_complete :
  ∏ {X : Type}, Pseudometric X → Type
```

[`metric_complete_nets`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L146) Uniform filter completeness is equivalent to convergence of all Cauchy nets.

```text
metric_complete_nets :
  ∏ {X : Type} (d : Pseudometric X),
  complete (metric_uniformity d)
  ↔ (∏ (J : Type) (I : Direction J) (p : J → X),
     metric_cauchy d I p → exists_merely (metric_limit d I p))
```

[`complete_metric_sequences`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v#L134) Filter completeness implies sequential completeness via nets indexed by the naturals.

```text
complete_metric_sequences :
  ∏ {X : Type} (d : Pseudometric X),
  complete (metric_uniformity d) → metric_complete d
```

[`metric_samples`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L94) Choose centers $p_n$ so the ball of dyadic radius about $p_n$ belongs to the filter.

```text
metric_samples :
  ∏ {X : Type}, Pseudometric X → Filter X → (ℕ → X) → Type
```

[`samples_cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L98) These centers form a Cauchy sequence.

```text
samples_cauchy :
  ∏ {X : Type} (d : Pseudometric X) {F : Filter X} {p : ℕ → X},
  metric_samples d F p → metric_cauchy d sequence_direction p
```

[`metric_completeness`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v#L125) For the converse, add mere existence of such a sequence of centers for each Cauchy filter.

```text
metric_completeness :
  ∏ {X : Type} (d : Pseudometric X),
  complete (metric_uniformity d)
  ↔ metric_complete d
    × (∏ F : Filter X,
       cauchy (metric_uniformity d) F → exists_merely (metric_samples d F))
```

[`closed_metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSubspaces.v#L44) Closed subspaces inherit sequential completeness.

```text
closed_metric_complete :
  ∏ {X : Type} (d : Metric X) (A : Subset X),
  metric_complete d
  → closed (metric_topology d) A → metric_complete (subspace_metric d A)
```

## 8.4 The real line

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#84-the-real-line)

[`RealDistance.absolute`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v#L20) Restrict the complex norm to real scalars.

```text
RealDistance.absolute :
  D → D
```

[`real_distance`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v#L91) Apply that absolute value to the difference.

```text
real_distance :
  D → D → D
```

[`real_metric_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v#L173) The real metric is sequentially complete.

```text
real_metric_complete :
  metric_complete real_metric
```

[`real_metric_error`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v#L178) A closed tail estimate from $N$ gives $d(x_i,x)\le\varepsilon$ for every $i\ge N$. Use a smaller tolerance for an open ball.

```text
real_metric_error :
  ∏ (p : ℕ → D) (c : RealLimits.cauchy p) {e : E} {n : ℕ},
  RealLimits.tail p e n
  → ∏ i : ℕ,
    (n ≤ i)%nat → real_distance (p i) (RealLimits.limit p c) ≤ (error_radius e).1
```

Compare [the cut estimate](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#65-limits-of-real-sequences) and [uniform spaces](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#75-uniformity-and-function-spaces).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md)
