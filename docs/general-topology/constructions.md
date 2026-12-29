# 4. Products, quotients and attachments

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Which way do maps go?

Given functions $f_j:X\to Y_j$, the initial topology on $X$ is the coarsest one making all of them continuous. Its generators are inverse images of opens. To define a continuous map **into** this topology, check its components. Dually the final topology along $q:X\to Y$ declares $V$ open precisely when $q^{-1}V$ is open. Check a map **out of** that topology after composing with $q$. Neither construction requires $q$ to be surjective or the $f_j$ to separate points.

Here is a way to recognize an initial topology on a fixed carrier. Mutual continuity of the identity replaces comparison of two collections of generators. The second hypothesis says the topology has the same test for maps in as the initial topology, just for the identity function needed here.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.

Section Coordinates.
  Context {X J : Type} {Y : J → Type} (T : Topology X)
    (S : ∏ j, Topology (Y j)) (f : ∏ j, X → Y j).

  Example recognize_initial
    (c : ∏ j, continuous T (S j) (f j))
    (h : continuous (initial_topology S f) T (id X)) :
    T = initial_topology S f.
  Proof.
    apply topology_ext.
    - exact h.
    - exact ((initial_universal T S f (id X)).2 c).
  Defined.

  Definition assemble (c : ∏ j, continuous T (S j) (f j)) :
    ContinuousMap T (product_topology S) :=
    ContinuousMap.literal {|
      map := λ x j ↦ f j x;
      witness := (product_universal T S (λ x j ↦ f j x)).2 c |}.

  Example at_index (c : ∏ j, continuous T (S j) (f j)) (x : X) (j : J) :
    assemble c x j = f j x := refl _.
End Coordinates.
```

The [general construction](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v) takes the dependent product $\prod_j Y_j$ as its carrier. The index type can have its own universe. `evaluation_embedding` tells when evaluation into the product recovers a space as a subspace. One needs injectivity as well as equality with the initial topology. The separation tests in [Products](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Products.v) give a way to establish these two facts.

## Rectangles, boxes and sums

For two spaces it can be easier to work with ordered pairs. The following diagonal is continuous because each projection is the identity. The same calculation applies to a pair of different maps.

```rocq
Example diagonal {X} (T : Topology X) :
  continuous T (binary_product T T) (λ x ↦ (x,x)) :=
  (binary_product_universal T T T (λ x ↦ (x,x))).2
    (continuous_id T, continuous_id T).

Example fold_copies {X J : Type} (T : Topology X) :
  continuous (sum_topology (λ _ : J ↦ T)) T (λ z ↦ z.2) :=
  (sum_universal (λ _ : J ↦ T) T (λ z ↦ z.2)).2 (λ _ ↦ continuous_id T).
```

A rectangle has two open factors. A basic product neighborhood tests finitely many coordinates, as encoded by a `FiniteMeet` tree. A box may restrict all coordinates. For `Fin n` the distinction disappears by [finite_product_box](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/ProductBases.v), a path permitting substitution. For an open projection one can replace a single coordinate of a tuple already in the source. `projection_open` takes decisions for equality with that index and sethood for transport. `projection_open_classical` supplies the decisions. Closedness of projections can fail, as shown by the [projection example](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/ProjectionExample.v).

A disjoint union has dependent sum carrier. A map out of it restricts to one map on each summand. The two directions of `sum_universal` simply exchange arguments. For bundled spaces `sum_space` takes sethood of the indexing type, as the tags survive in the result. The product needs only pointwise sethood.

## Descending through a quotient

A [quotient map](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Quotients.v) is surjective and reflects as well as preserves openness by preimage. Open continuous surjections and closed continuous surjections are useful sources. Suppose $f$ factors through $q$ as $gq$. We can prove continuity of $g$ separately from the construction of its values. The following proof also works with pointwise agreement.

```rocq
Example descend {X Y Z} {T : Topology X} {S : Topology Y} {R : Topology Z}
  (q : X → Y) (g : Y → Z) (f : X → Z) (h : is_quotient_map T S q)
  (e : f ∼ g ∘ q) (c : continuous T R f) : continuous S R g.
Proof.
  apply ((quotient_universal h g).2).
  exact (continuous_of_pt_eq e c).
Defined.

Example through_two {X Y Z} {T : Topology X} {S : Topology Y} {R : Topology Z}
  (q : X → Y) (p : Y → Z) (a : is_quotient_map T S q) (b : is_quotient_map S R p)
  {W} (V : Topology W) (g : Z → W) (c : continuous T V (g ∘ p ∘ q)) :
  continuous R V g :=
  (quotient_universal b g).2 ((quotient_universal a (g ∘ p)).2 c).
```

The topology never selects a representative. For a relation, `identification_topology` uses the existing set quotient and `identification_quotient` proves its map is quotient. Use the quotient eliminator to construct $g$ when the target is a set and its values respect the relation. For an indexed partition, `Decomposition.block`, `block_inhabited` and `unique_block` supply the corresponding map to the index type. Its value computes from the center of the unique block witness. `fiber_decomposition_homeomorphism` compares the two descriptions for a surjection onto a set. Saturated subsets are unions of fibers. `closed_iff_upper_semicontinuous` replaces the closed map test by one about shrinking to saturated neighborhoods.

## Gluing along a subspace

For $A\subseteq X$ and $f:A\to Y$, start with the binary sum. Identify the left point represented by $a$ with the right point $f(a)$ and use the final topology. The gluing equation is a path supplied by the quotient. A reflexivity proof would require the two injections to compute to the same term.

```rocq
Example seam {X Y} (A : Subset X) (f : (∑ x, A x) → Y) (a : ∑ x, A x) :
  Attaching.inl A f a.1 = Attaching.inr A f (f a) :=
  Attaching.cocone A f a.
```

The [attachment results](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Attaching.v) distinguish the two pieces. With closed $A$ and $X$ a set, `outside_homeomorphism` identifies the complement with its image. The embedding of the right piece uses sethood of $Y$, continuity on $A$ and an `InteriorOn T` for an ambient open trace. The latter is a local requirement of that construction. The injections, their continuity and the gluing path can all be used before making such a choice.
