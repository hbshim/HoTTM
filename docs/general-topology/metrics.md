# 11. Metric spaces

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md) · [Interfaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/interfaces.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md#metric-spaces)

## Distances and radii

A distance gives two useful tests. At one point $x$ it measures how much of a set around $x$ we can use. At all points simultaneously it controls pairs independently of where they lie. The first test gives a topology. The second gives a uniformity and hence a notion of completeness. We can use both tests before requiring distinct points to be distinguishable.

Use [Metrics](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Metrics.v) for the basic structures. [MetricConvergence](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricConvergence.v) adds maps and limits. The next three branches are [subspaces and the discrete metric](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSubspaces.v), [sequences and countable bases](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/MetricSequences.v), and [the real line](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v) with its [error bounds](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetricLimits.v). The following client uses the three branches together. It imports the analysis and arithmetic interfaces explicitly for their named operations.

```rocq
From HoTTM.Mathematics.Topology Require Import
  MetricSubspaces MetricSequences RealMetricLimits.
From HoTTM.Mathematics.Analysis Require Import Completeness.
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.
Local Open Scope metric_scope.
Local Open Scope subset_scope.
Local Notation O := (CommutativeRing.zero RealRing.ring).
Local Notation I := (CommutativeRing.one RealRing.ring).
```

Open `metric_scope` locally or write `(a < b)%metric`. The operations `<`, `≤` and `+` use the ordered ring of Dedekind reals. The ring instance keeps addition at the same universes in all occurrences of the triangle inequality. `RealOrder.strict` and `RealOrder.weak` identify its order relations with the [order of cuts](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v). The carrier of points can live at its own universe level. A map can go to a carrier at a different level. The value type in these modules is fixed.

A `Pseudometric X` consists of a real function $d(x,y)$, nonnegativity, $d(x,x)=0$, symmetry and the triangle inequality. `Metric X` has the same five fields and the further implication $d(x,y)=0\to x=y$. Write `distance d x y` using the inherited pseudometric view. The generated `Metric.pseudometric` coercion supplies this view. It computes by projection.

```rocq
Definition collapse (X : Type) : Pseudometric X.
Proof.
  refine 'Pseudometric.literal {|
    distance := λ _ _ ↦ O;
    nonnegative := λ _ _ ↦ Order.irreflexive RealOrder.cone O;
    diagonal := λ _ ↦ refl _;
    symmetric := λ _ _ ↦ refl _;
    triangle := _ |}.
  intros x y z. rewrite (CommutativeRing.add_zero RealRing.ring O).
  exact (Order.irreflexive RealOrder.cone O).
Defined.

Example collapse_value {X} (x y : X) : distance (collapse X) x y = O := refl _.

Definition separated_over {X} (d : Pseudometric X)
  (s : ∏ x y, distance d x y = O → x = y) :
  MetricStructure.MetricStructure X d :=
  @MetricStructure.literal X d {| separated := s |}.
```

The first example has every distance zero. All its positive balls are the entire type. Separation would force every two points to coincide. The last example illustrates the fixed-parent interface. Use `MetricStructure.pred X d` for the condition over an existing pseudometric, or `MetricStructure.literal` for the extra structure. Use `Metric.literal` with all six named fields to specify a new metric directly. For raw distance functions the generated `Pseudometric.distance_pred` and `Metric.distance_pred` describe the data still required. The [index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md#metrics) lists the remaining predicates and field projections.

For a metric there is an additional useful consequence. The type $d(x,y)=0$ is a proposition since the reals form a set. It is reflexive and implies $x=y$. The general criterion `set_of_reflexive_prop_relation` now gives `metric_carrier_set d`. This proves sethood from the separation law, with no extra field or truncation hypothesis on $X$.

## From distances to open sets

A `Radius` is a pair $(r,p)$ with $p:0<r$. Its real component is `r.1` in the code. Write $B_d(x,r)=\{y\mid d(x,y)<r\}$. If $y$ lies in that ball, the exact residual $r-d(x,y)$ is a positive radius. The triangle inequality puts the entire ball of this radius about $y$ inside the original ball.

```rocq
Section Balls.
  Context {X : Type} (d : Pseudometric X) (x y : X) (r : Radius).

  Example membership : metric_ball d x r y = (distance d x y < r.1) := refl _.

  Definition room (p : metric_ball d x r y) :
    metric_ball d y (remaining_radius p) ⊆ metric_ball d x r := ball_inside d p.

  Example ball_is_local : neighborhood (metric_topology d) x (metric_ball d x r) :=
    local_base_member (metric_ball_base d x) r.

  Example collapse_fills (z : X) : metric_ball (collapse X) x r z := r.2.
End Balls.
```

`remaining_radius` computes a real difference. In contrast, `common_radius` and `radius_for_two_steps` assert mere existence. To refine two positive radii we can take a positive rational in each interval and compare the rationals. This needs no test for which real is smaller. To control two steps inside $r$, first find $0<u<r$ and refine $u$ and $r-u$ together.

`contains_ball d x U` says that some $B_d(x,r)$ lies in $U$. The topology uses the [neighborhood construction](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md), so the pointwise criterion `metric_open` works by reduction. `metric_ball_open` uses the residual radius, and `metric_neighborhood` identifies the actual neighborhood predicate with `contains_ball`. The family of all balls about $x$ therefore gives `metric_ball_base d x`. For a countable family take `dyadic_base d x` instead. The [bisection errors](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v) supply the decreasing scale $2^{-n}$. The [sequence tests](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md) can use `metric_first_countable d`. A theorem asking for a simultaneous choice of points from traces still needs that input.

The uniformity has basic entourages $E_r=\{(x,y)\mid d(x,y)<r\}$. In `metric_uniformity` the square axiom follows from `radius_for_two_steps`. The path `metric_uniform_topology d` compares the topology from all entourages with the one defined directly from balls. A metric gives `metric_separated` and hence `metric_hausdorff`. The assertion `is_metrizable T` merely asserts the existence of a metric with topology $T$. To calculate distances, keep the metric itself.

## A discrete space and its subspaces

On a type with a supplied test for equality, take distance zero on equal inputs and one otherwise. The ball of radius one about a point consists of that point alone. Thus every subset is open. In a Cauchy net there is a tail of diameter strictly less than one. Its values are all equal, so the net converges even for an arbitrary direction type.

```rocq
Definition counting : Metric ℕ := discrete_metric nat_eq_dec.
Definition counted_space : MetricSpace :=
  MetricSpace.literal {| carrier := ℕ; metric := counting |}.

Example zero_to_one : distance counting 0%nat 1%nat = I := refl _.

Example counted_opens : topology (underlying_space counted_space) = discrete ℕ :=
  discrete_metric_topology nat_eq_dec.

Example counted_complete : complete (metric_uniformity counting) :=
  discrete_metric_complete nat_eq_dec.

Example count_every_map {Y} (S : Topology Y) (f : ℕ → Y) :
  continuous (metric_topology counting) S f.
Proof.
  refine '(transport (λ T ↦ continuous T S f) (discrete_metric_topology nat_eq_dec)⁻¹%_eq _).
  exact (λ _ _ ↦ One.pt).
Defined.
```

`MetricSpace` bundles just the carrier and metric. `underlying_space` supplies the corresponding [object of the category of spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md). Keep `d : Metric X` unbundled when studying several metrics on $X$. In particular, the same topology need not determine a unique distance or even a unique uniformity.

```rocq
Section Restriction.
  Context {X : Type} (d : Metric X) (A : Subset X).

  Example restricted_distance (u v : ∑ x, A x) :
    distance (subspace_metric d A) u v = distance d u.1 v.1 := refl _.

  Example restricted_topology :
    metric_topology (subspace_metric d A) = subspace (metric_topology d) A :=
    metric_subspace d A.

  Example closed_part (k : metric_complete d) (a : closed (metric_topology d) A) :
    metric_complete (subspace_metric d A) := closed_metric_complete d A k a.
End Restriction.
```

The distance on the subtype computes on the two first projections. The topology equality requires a proof. Pulling an ambient ball back along the inclusion gives a ball in the subtype, so the two neighborhood bases agree. For the last result, take the ambient limit. Its membership in the intersection closure follows from `sequential_below_closure`. Since $A$ itself is a closed superset, the limit belongs to $A$ and can be paired with this membership proof.

## Continuity with and without a supplied modulus

For $f:X\to Y$, `controls_at d e f x ε δ` is the inclusion
$$
B_d(x,\delta)\subseteq f^{-1}(B_e(f(x),\varepsilon)).
$$
At each $x$, require a suitable $\delta$ for every $\varepsilon$. The theorem `metric_continuity_at` converts this test to [continuity at a point](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md). In the forward direction take the inverse image of an open ball. In the reverse direction first fit a ball inside the given target neighborhood. `metric_continuity` applies this argument at all points. Uniform continuity switches the order of the quantifiers. One $\delta$ must now work at every $x$, which is exactly `metric_uniform_continuity` for the induced uniformities.

A proof of the existence of the radius is truncated. A `modulus_at` gives an actual function from output tolerances to input tolerances with a proof that it works. A `uniform_modulus` supplies this function for all points. Compose the functions in the order in which a tolerance travels through the maps.

```rocq
Section Control.
  Context {X Y Z : Type} (d : Pseudometric X) (e : Pseudometric Y)
    (h : Pseudometric Z) (f : X → Y) (g : Y → Z).

  Definition from_estimates
    (c : ∏ x ε, exists_merely (controls_at d e f x ε)) :
    continuous (metric_topology d) (metric_topology e) f :=
    (metric_continuity d e f).2 c.

  Example modulus_computes (a : uniform_modulus d e f)
    (b : uniform_modulus e h g) (r : Radius) :
    (compose_moduli a b).1 r = a.1 (b.1 r) := refl _.

  Example threshold_computes (x : X) (p : ℕ → X)
    (m : modulus_at d e f x) (a : metric_rate d p x) (r : Radius) :
    (map_metric_rate m a).1 r = a.1 (m.1 r) := refl _.

  Example limit_of_values (x : X) (p : ℕ → X)
    (m : uniform_modulus d e f) (a : metric_rate d p x) :
    sequence_limit (metric_topology e) (f ∘ p) (f x) :=
    sequence_limit_with_rate (map_metric_rate (specialize_modulus d e f m x) a).
End Control.
```

The rate in the last example is a threshold $N(\varepsilon)$ together with the estimate valid for all $n\geq N(\varepsilon)$. Applying a function with modulus $m$ gives the threshold $N(m(\varepsilon))$ by reduction. Use `continuous_with_modulus` or `uniform_with_modulus` to forget the explicit control once the estimate has served its purpose.

An `isometry` preserves all distances. Its modulus is the identity. A distance-preserving equivalence therefore yields a [homeomorphism](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md), and the identity theorem for spaces then identifies the underlying topological spaces. This last path concerns the topological bundles. It does not assert equality of the chosen distances.

```rocq
Example preserve_space (X Y : MetricSpace)
  (f : MetricSpace.carrier X ≃ MetricSpace.carrier Y)
  (s : isometry (MetricSpace.metric X) (MetricSpace.metric Y) f) :
  underlying_space X = underlying_space Y := isometry_space_eq X Y f s.
```

## Limits and completeness

A filter converges to $x$ just when it contains every ball at $x$. Specializing to tail filters gives the net and sequence tests. A net is metric Cauchy if, for each radius $r$, there is a tail on which every two values have distance less than $r$. The [uniform definition](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md#cauchy-filters) instead asks for a member of the tail filter of small diameter. To pass from a tail to such a member, take a smaller radius for two steps and a ball at the first value of the corresponding tail. This ball contains the tail, and any two of its points lie within the original tolerance.

```rocq
Section Limits.
  Context {X J : Type} (d : Pseudometric X) (D : Direction J)
    (p : J → X) (x : X).

  Example by_balls (h : ∏ r, eventually D p (metric_ball d x r)) :
    net_limit (metric_topology d) D p x := (metric_net_limit d D p x).2 h.

  Example by_diameters (c : metric_cauchy d D p) :
    cauchy_net (metric_uniformity d) D p := (metric_cauchy_iff d D p).2 c.

  Example sequences_suffice_with_samples
    (k : metric_complete d)
    (s : ∏ F, cauchy (metric_uniformity d) F → exists_merely (metric_samples d F)) :
    complete (metric_uniformity d) := (metric_completeness d).2 (k,s).
End Limits.
```

There are three useful levels of the argument.

1. `metric_complete_nets` characterizes completeness for filters by convergence of all metric Cauchy nets. For the converse use the [canonical net of a filter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md), whose indices already include the selected points. No choice function on filter members is needed.
2. `metric_complete` is the ordinary sequential assertion. `complete_metric_sequences` gives it from filter completeness. To recover every Cauchy filter from sequences, `metric_completeness` identifies the precise extra information in the example above.
3. `metric_samples d F p` says $B_d(p_n,2^{-n})\in F$ for every $n$. Two such balls meet by properness, so `samples_cauchy` follows by the triangle inequality. A limit of the sample sequence gives a limit of $F$ by `samples_limit`. Conversely, if $F$ has a limit, the constant sequence there is a sample. Knowing separately that a center exists at each precision does not supply the entire sequence.

## The real line and closed error bounds

`real_distance x y` computes the norm of the scalar $y-x$. [RealDistance](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/RealMetric.v) restricts the [complex norm](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v) along the scalar embedding. The equality of squares gives invariance under negation. The additive law of the embedding carries the triangle inequality to scalars. In particular $|a|\leq t$ is equivalent to the two inequalities $a\leq t$ and $-a\leq t$.

The [analysis development](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Completeness.md) describes errors by rational tests on lower cuts. `error_size e` is the image of zero under translation by the tolerance $e$. The positive real it determines is `error_radius e`. A test `RealLimits.within e x y` moves a rational point back by $e$ from the lower cut of $x$ to that of $y$. Equivalently, $x-y\leq e$. Applying this in both directions gives `real_distance_bound`. This equivalence uses a closed bound, so it retains the threshold in the analysis estimate exactly.

```rocq
Section RealLine.
  Local Notation R := Dedekind.Real.Real.
  Context (p : ℕ → R).

  Example two_sides (e : RationalScale.E) (x y : R) :
    RealLimits.close_at e x y ↔ real_distance x y ≤ (error_radius e).1 :=
    real_distance_bound e x y.

  Definition limit_of_cauchy (c : metric_cauchy real_metric sequence_direction p) : R :=
    RealLimits.limit p ((real_metric_cauchy p).1 c).

  Example realizes_limit (c : metric_cauchy real_metric sequence_direction p) :
    sequence_limit (metric_topology real_metric) p (limit_of_cauchy c) :=
    (real_sequence_limit p _).2 (RealLimits.complete p ((real_metric_cauchy p).1 c)).

  Example keep_the_error (c : RealLimits.cauchy p) (e : RationalScale.E)
    (n : ℕ) (t : RealLimits.tail p e n) (i : ℕ) (h : nat_le n i) :
    real_distance (p i) (RealLimits.limit p c) ≤ (error_radius e).1 :=
    real_metric_error p c t i h.
End RealLine.
```

For a strict test of radius $r$, `error_refinement r` gives a rational error strictly below $r$. This yields both directions of `real_metric_cauchy` and `real_metric_limit`. The actual cut constructed by `RealLimits.limit` witnesses `real_metric_complete`. The result is sequential completeness. The sample condition above still matters for an arbitrary filter.

The real ring and its order already depend on `Logic.lem` in this revision. In particular the computation of a modulus by projection can coexist with a classical dependency in the type of its correctness proof. Run `Print Assumptions real_metric_complete.` or `Print Assumptions dyadic_small.` to inspect individual dependencies. The metric modules add no axiom of countable choice, resizing or completeness.
