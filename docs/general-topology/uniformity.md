# 9. Uniformities and proximity

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Comparing two points at once

A topology lets the neighborhood vary independently at every point. A uniformity supplies relations $E\subseteq X\times X$ that test closeness across the whole space. The ball $E[x]$ consists of $y$ with $(x,y)\in E$. The [entourage interface](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Uniformities.v) requires upward closure and finite intersections, inclusion of the diagonal, closure under converse, and a smaller entourage whose two successive steps imply one step in $E$. `twice_below` expresses the last comparison without forming an image of a space of triples.

For a first example let a relation qualify precisely when it contains **all** pairs. This defines the coarsest uniformity, including on the empty type. The full relation works for every square condition.

```rocq
From HoTTM.Mathematics.Topology Require Import CompactProximity.
Local Open Scope subset_scope.

Definition coarse_uniformity (X : Type) : Uniformity X.
Proof.
  refine '(@Uniformity.literal X {|
    entourage := λ E ↦ full ⊆ E;
    whole := subset_refl _;
    upward := λ E F s e p a ↦ s p (e p a);
    inter := λ E F e f p a ↦ (e p a, f p a);
    diagonal := λ E e x ↦ e (x,x) One.pt;
    inverse := λ E e p a ↦ e (@Sig.pair X (λ _ ↦ X) p.2 p.1) One.pt;
    square := _ |}).
  intros E e. apply ptr. refine '(@Sig.pair _ _ full _).
  exact (subset_refl _, λ x y z _ _ ↦ e (x,z) One.pt).
Defined.

Example coarse_balls {X} (E : Subset (X × X))
  (e : entourage (coarse_uniformity X) E) (x y : X) : ball E x y :=
  e (x,y) One.pt.

Example any_map_into_coarse {X Y} (D : Uniformity X) (f : X → Y) :
  uniformly_continuous D (coarse_uniformity Y) f :=
  λ V v ↦ Uniformity.upward D (λ p _ ↦ v (pair_map f p) One.pt) (Uniformity.whole D).
```

A point supplies a diagonal pair in each entourage, so `entourage_filter D x` is a proper filter. Separating this step from the axioms keeps empty subspaces available. For `uniform_topology D` the balls form a local base. A ball is a neighborhood of its center, even when the ball itself is not open. `uniform_regular` proves regularity. On sets `uniform_hausdorff` characterizes the Hausdorff property by separation of distinct points by entourages.

## Generators, maps and covers

Uniform continuity pulls each target entourage back along `pair_map f`. A uniform cover is refined by the balls of one entourage. `uniform_cover_test` gives the equivalent condition on inverse images of such covers. Passing from a single entourage to its balls gives ordinary continuity. Conversely compactness lets finitely many local controls give a single uniform control.

```rocq
Example compact_test {X Y} (D : Uniformity X) (E : Uniformity Y)
  (k : compact_space (uniform_topology D)) (f : X → Y) :
  continuous (uniform_topology D) (uniform_topology E) f ↔ uniformly_continuous D E f :=
  (λ c ↦ compact_uniform_continuity k c, λ u ↦ uniform_continuous u).
```

[Generated uniformities](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/UniformBases.v) begin with relations containing the diagonal and admitting refinements for converses and squares. Close under finite intersection and enlargement. The weak uniformity of a family $f_j$ uses inverse images of entourages in the factors. `weak_uniform_test` reduces a mapping problem to those factors. `weak_uniform_eq` identifies its topology by a path. Thus one can use a theorem formulated for an initial topology directly on a product uniformity.

```rocq
Example product_comparison {J} {Y : J → Type} (D : ∏ j, Uniformity (Y j)) :
  uniform_topology (product_uniformity D) = product_topology (λ j ↦ uniform_topology (D j)) :=
  weak_uniform_eq D (λ j (p : ∏ i, Y i) ↦ p j).
```

## Cauchy filters

A subset has small diameter for $E$ if every pair of its points belongs to $E$. A filter is Cauchy if it contains such a subset for every entourage. A convergent filter is Cauchy by the symmetric square property. A cluster point of a Cauchy filter is already a limit. [Completeness](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v) asks for mere existence of a limit. The corresponding net test uses the tail filter.

```rocq
Example cauchy_image {X Y} {D : Uniformity X} {E : Uniformity Y}
  {f : X → Y} (u : uniformly_continuous D E f) (F : Filter X) (x : X)
  (l : filter_limit (uniform_topology D) F x) : cauchy E (map_filter f F) :=
  uniform_cauchy_map u (convergent_cauchy l).
```

`uniform_cauchy_map` works even without the displayed limit. A ball around the image of a point of a small source member suffices. This keeps the target test small when a direct image would raise its universe. `complete_product` works for separated complete factors on sets, using uniqueness to assemble the limits. `closed_complete` handles a closed subspace. Total boundedness asks for a finite subcover by balls for each entourage. Compact spaces are complete and totally bounded. `complete_totally_bounded_compact` takes the ultrafilter refinement hypothesis discussed in [Chapter 6](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md).

## Nearness of subsets

A [proximity](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Proximity.v) tests pairs of subsets. The fields express farness of the empty set, nearness upon overlap, symmetry, additivity under union and separation of far sets. `strong_inclusion D A B` means that $A$ is far from the complement of $B$. `strong_interpolate` inserts an intermediate strongly included set. Neighborhoods are recovered by strong inclusion of singletons. Nearness to a singleton characterizes closure.

```rocq
Example point_test {X} (s : is_set X) (P : Proximity X) (A : Subset X) (x : X)
  (a : Proximity.near P (singleton s x) A) :
  closure (proximity_topology P s) A x :=
  (proximity_closure P s A x).2 a.

Example forget_twice {X} (s : is_set X) (D : Uniformity X) :
  uniform_topology D = proximity_topology (uniform_proximity D) s :=
  topology_ext _ _ (λ U ↦ (induced_proximity_topology D s U).1)
    (λ U ↦ (induced_proximity_topology D s U).2).
```

For the [induced proximity](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/UniformProximity.v), every entourage must contain a pair from $A$ and $B$. The second proof turns agreement about each open into equality of the two topologies. A uniformly continuous map preserves this nearness, and a proximity map is continuous. In the [compact case](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactProximity.v) the elementary relation tests whether the two closures meet. `elementary_proximity` constructs it on a compact Hausdorff set. `compact_proximity_unique` compares the relations on every pair of subsets when the induced topology is compact.
