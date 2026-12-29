# 7. Components and continua

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Testing connectedness in the ambient space

Imagine two opens $U,V$ covering a subset $A$, with disjoint traces on $A$. If one can exhibit a point in each trace, $A$ is disconnected. [Connectedness](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Connectedness.v) rules out those data. The opens may intersect away from $A$. This test applies to the empty subset and to predicates whose values are too large for the open-set family of the ambient topology.

A continuous image is connected because a proposed separation pulls back. If a connected $A$ is contained in $B$ and $B$ in the closure of $A$, an open trace on $B$ that misses $A$ would also miss its closure. In particular, closure preserves connectedness. Both arguments can be combined without an intermediate subspace.

```rocq
From HoTTM.Mathematics.Topology Require Import ClopenBases.
Local Open Scope subset_scope.

Example close_an_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (A : Subset X) (a : connected T A) :
  connected S (closure S (direct_image f A)) :=
  connected_closure (connected_image c a).

Example join_at {X J} (T : Topology X) (B : J → Subset X) (z : X)
  (shared : ∏ j, B j z) (each : ∏ j, connected T (B j)) :
  connected T (indexed_union B) := connected_union B each z shared.
```

In the second argument a separation of the union must place every member on the side containing $z$. Membership in the union is truncated. Elimination into a contradiction suffices, so there is no need to assign an index to each point in the union.

## Components of a subset

Two points belong to the same component of $A$ when they lie in some connected subset of $A$. The witness is a small subset containing both points. Its mere existence defines `component_in T A x y`. The universe of that existence statement can be higher than the membership universe of $A$. One may still test the resulting component for connectedness directly.

```rocq
Section Pieces.
  Context {X : Type} (T : Topology X) (A : Subset X) (x : X).

  Example inside_the_piece (c : connected T A) (a : A x) :
    A ⊆ component_in T A x := component_intro c (subset_refl A) a.

  Example piece_connected : connected T (component_in T A x) :=
    component_connected T A x.

  Example small_test (y : X) (m : component_in T A x y) :
    component_set T A x y := (component_spec T A x y).2 m.
End Pieces.
```

`component T x` specializes $A$ to the whole space. The last example passes through a decided truth value to get a small representative. [Components](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Components.v) uses this representation for topological tests. For closedness let $C$ be the small component and let $y$ be in its closure. The subset
$$
C\subseteq C\cup\{y\}\subseteq\overline C
$$
in the middle is small and connected. It exhibits $y$ as a point of the same component. This is the argument of `component_closed`. It avoids needing a small representative of the entire closure.

Local connectedness supplies connected neighborhoods inside prescribed opens. Any component of an open set then contains a neighborhood of each of its points. The converse on a set uses precisely these open components as neighborhoods.

```rocq
Example open_piece {X} {T : Topology X} (l : locally_connected T)
  (U : Subset X) (o : is_open T U) (x : X) :
  is_open T (component_set T U x) := locally_connected_component l o x.
```

`locally_connected_quotient` passes the local property down a quotient. Total disconnectedness demands that any two points in a connected subset agree. For a product it suffices to project that subset onto each factor and use function extensionality. The converse problem of proving a product connected uses `connected_product`. Given two tuples to be separated, change only the coordinates tested by a finite cylinder around the second tuple. A single change moves along a connected image of one factor. The finite tree of tests organizes the iteration. Sethood of the index supports transport in a dependent family. The proof needs no starting tuple chosen independently of the proposed separation.

## Directed intersections

In [Continua](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Continua.v), `continuum T` combines compactness, Hausdorffness and connectedness. A `subcontinuum T K` asks for compactness and connectedness of the subset, with separation supplied by the ambient space where needed. Neither convention entails an inhabitant. Supply inhabitation separately in results that assert it.

```rocq
Example singleton_continuum {X} (s : is_set X) (T : Topology X) (x : X) :
  subcontinuum T (singleton s x) :=
  (compact_singleton s T x, connected_singleton s T x).

Example common_point {X J} {T : Topology X} (h : hausdorff T)
  (K : J → Subset X) (i : J)
  (d : ∏ j k, exists_merely (λ l ↦ K l ⊆ K j ∩ K k))
  (c : ∏ j, subcontinuum T (K j)) (b : ∏ j, inhabited (K j)) :
  inhabited (indexed_intersection K) :=
  (intersection_of_continua h K i d c b).1.
```

The second projection gives a subcontinuum. The key lemma `directed_inside` says that if an open contains the intersection, it already contains some member. Otherwise the closed traces outside the open would have the finite intersection property inside a fixed compact member. A separation of the intersection can then be tested on a sufficiently small member. A linear order on the indices is unnecessary.

`irreducible_about` expresses minimality among subcontinua containing a prescribed set. `cut_point`, `cutting` and `separates_at` describe separation after deleting a point. These predicates do not assert existence of extremal subcontinua, paths or an order on the points. In particular, the equality appearing in total disconnectedness is ordinary HoTTM equality. A continuous path needs a topological parameter space.

## From components to clopen neighborhoods

In a locally connected space the components are clopen. The cover of the space by its components therefore has a finite subcover in the compact case. `finitely_many_components` expresses finiteness by the same finite trees used for covers in [Chapter 6](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md). A related observation concerns a cutting. Each open side with the cut point restored is closed. A separation of that closed piece would give an open part away from the cut point separating the entire space. `connected_with_boundary_point` isolates this argument, and `cutting_left` and `cutting_right` give the two subcontinua.

For the reverse problem of separating points by clopen sets, consider the intersection of **all** clopen neighborhoods of $x$ in a compact Hausdorff space. The family is directed by binary intersection. If two disjoint opens cover the intersection, some clopen neighborhood already lies inside their union. Its trace on the side containing $x$ is another clopen neighborhood. It must contain the entire intersection. The reduction from a relative separation to disjoint ambient opens uses compact separation, just as for directed intersections of continua.

Thus the intersection is connected. If every connected subset has at most one point, the intersection consists of $x$ alone and one of its defining neighborhoods lies inside each open containing $x$. The [clopen basis theorem](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/ClopenBases.v) uses the possibly large intersection directly.

```rocq
Example distinguish_by_clopens {X} (s : is_set X) {T : Topology X}
  (k : compact_space T) (h : hausdorff T) (d : totally_disconnected T) :
  clopen_separation T := (compact_clopen_separation s k h).1 d.

Example refine_to_clopens {X} {T : Topology X} (k : compact_space T)
  (h : hausdorff T) (d : totally_disconnected T) : zero_dimensional T :=
  compact_zero_dimensional k h d.
```
