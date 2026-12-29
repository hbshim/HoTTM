# 6. Separation, covers and compactness

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/connectedness.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## From separation to uniqueness

[Separation](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Separation.v) starts with two points. A $T_0$ test distinguishes them by membership in an open set. The $T_1$ condition lets us prescribe which of two distinct points belongs to the open set. In a Hausdorff space they have disjoint open neighborhoods. For a set, `t1_singletons` identifies the second test with closedness of singletons. The set hypothesis makes equality between points a proposition.

If a filter converges to two distinct points, their disjoint neighborhoods would have inhabited intersection. This gives `filter_unique` and hence `net_unique`. A useful consequence goes beyond proving an equation. Given mere existence of a limit, the type of pairs consisting of a point and its limit proof is a proposition. We can recover the pair by truncation elimination.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.
Local Open Scope subset_scope.

Definition limit_value {X} (s : is_set X) {T : Topology X} (h : hausdorff T)
  (F : Filter X) (m : exists_merely (filter_limit T F)) : X :=
  (hausdorff_limit s h F m).1.

Example limit_value_spec {X} (s : is_set X) {T : Topology X} (h : hausdorff T)
  (F : Filter X) (m : exists_merely (filter_limit T F)) :
  filter_limit T F (limit_value s h F m) :=
  (hausdorff_limit s h F m).2.
```

This construction is especially useful for indexed families. Recover each unique value to obtain a function. It gives no procedure for picking an arbitrary cluster point with several possible values. Two other manifestations of separation are `equalizer_closed` for maps into a Hausdorff set and `dense_agreement` for equality on a dense subset. `kernel_pair_closed` treats the two-variable relation of having the same image.

## Shrinking neighborhoods

Regularity separates a point from a closed set. Normality separates two closed sets. In [Regularity](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Regularity.v) the additional $T_1$ condition is written explicitly in `t3` and `t4`. In a regular space one can fit the closure of an open neighborhood inside any prescribed open neighborhood. Normality lets one do this for a whole closed set.

```rocq
Example inside_regular {X} {T : Topology X} (r : regular T)
  (U : Subset X) (o : is_open T U) (x : X) (u : U x) :
  exists_merely (λ G ↦ is_open T G × (G x × (closure T G ⊆ U))) :=
  (regular_shrink T).1 r U o x u.

Example inside_normal {X} {T : Topology X} (n : normal T)
  {A U : Subset X} (a : closed T A) (o : is_open T U) (s : A ⊆ U) :
  exists_merely (λ G ↦ is_open T G × ((A ⊆ G) × (closure T G ⊆ U))) :=
  normal_shrink n a o s.
```

Here $G$ is small and its closure can be large. The inclusion is well typed without requiring the two predicates to live in the same universe. For permanence results consult `induced_regular`, `regular_product`, `normal_closed_image` and `normal_closed_subspace`.

## Compactness of a subset

A family $B:J\to\mathcal P(X)$ covers $A$ if $A\subseteq\bigcup B$. A refinement asks for containment in some member, separately for each refining set. [Covers](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Covers.v) reuses the finite tree of generators for unions. The empty tree evaluates to the empty set, a leaf to the indicated member and a branching node to union. Here is the computation for a family with repeated indices allowed.

```rocq
Example two_members {X J} (B : J → Subset X) (i j : J) :
  finite_join B (meet_pair (meet_generator i) (meet_generator j)) = B i ∪ B j :=
  refl _.
```

[Compactness](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v) of $A$ asks for mere existence of such a finite subcover of each open cover of $A$. `compact_space T` specializes to the full subset. The universe of cover indices matters when applying a compactness proof to a family indexed by sets or filters. Let the use of the theorem determine that level.

To prove that the continuous image of a two-point set is closed, combine compactness of each singleton with the union, image and Hausdorff theorems. We need neither decidable equality on the source nor injectivity of the map.

```rocq
Example two_images_closed {X Y} (s : is_set X) (T : Topology X) (S : Topology Y)
  (h : hausdorff S) (f : X → Y) (c : continuous T S f) (x y : X) :
  closed S (direct_image f (singleton s x ∪ singleton s y)).
Proof.
  apply (compact_closed h).
  apply (compact_image c).
  exact (compact_join (compact_singleton s T x) (compact_singleton s T y)).
Defined.

Example continuous_equivalence {X Y} {T : Topology X} {S : Topology Y}
  (k : compact_space T) (h : hausdorff S) (f : X ≃ Y) (c : continuous T S f) :
  Homeomorphism T S := compact_homeomorphism k h f c.
```

The second proof uses the closed map theorem. Every closed subset of the compact domain is compact and every compact subset of the Hausdorff range is closed. Thus the inverse is continuous. For compactness of a large closure inside a compact subset, `compact_closure_in` works with closed tests defining that closure. See [compact subsets](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactSubsets.v) for point versus compact separation, disjoint compact sets and normality of compact Hausdorff spaces.

## Passing between compactness tests

An open cover without a finite subcover gives complements having the finite intersection property. The corresponding filter is the basis of `fip_compact` and `filter_to_compact`. In the other direction `compact_filter` gives a cluster point for every filter. `compact_net` and `compact_of_net` use the [filter and net constructions](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md). For an ultrafilter every cluster point is a limit. We can therefore evaluate a convergent ultrafilter on a compact Hausdorff space without an arbitrary selection.

```rocq
Definition ultra_value {X} (s : is_set X) {T : Topology X}
  (k : compact_space T) (h : hausdorff T) (F : Filter X) (u : ultrafilter F) : X :=
  limit_value s h F (compact_ultra k F u).
```

For a product, project an ultrafilter to each factor. `ultra_product` uses uniqueness as above to assemble the tuple. `compact_product` also takes existence of ultrafilter refinements on the product carrier. This last step is a hypothesis, even when all factors are compact Hausdorff. No unrestricted product theorem is implicit in the example.

## Compactifications and refinements

`locally_compact` means every neighborhood contains a compact neighborhood. [Compactifications](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactifications.v) uses a dense embedding into a compact Hausdorff space. Adjoin a point using $X+1$. An open containing the new point must contain the complement of some compact closed subset of $X$ on the old side. A cover member at infinity leaves at most this compact part to cover. Local compactness allows separation from the new point. Noncompactness ensures density of the old copy.

```rocq
Example add_infinity {X} (T : Topology X) (h : hausdorff T)
  (l : locally_compact T) (n : compact_space T → 0) :
  compactification T (one_point T) Sum.inl :=
  one_point_compactification T h l n.
```

`dominates` asks for a continuous factorization. Uniqueness follows from dense agreement. `equivalent_compactifications` compares mutually inverse extensions. For the categorical universal property see [Chapter 8](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md).

For second countability one uses a basis indexed by natural numbers. `second_separable` takes points marked in inhabited basic opens. `second_lindelof` uses a chosen covering member for each eligible basic open. These data permit simultaneous selections. `countably_compact` restricts the covers themselves to sequences.

A locally finite family meets only finitely many members near each point. This makes the union of a locally finite family of closed sets closed. [Paracompactness](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Paracompactness.v) includes Hausdorffness and requires a locally finite open refinement of each open cover. `paracompact_normal` proves normality on a set. Star and barycentric refinements have separate tests. [Baire spaces](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Baire.v) require countable intersections of dense opens to be dense. `g_delta_baire` obtains this for a $G_\delta$ subspace of a compact regular space given a rule selecting admissible closed stages for the nested construction. The finite intersection argument `nested_fip` needs no such selection.

## Nonempty intersections and dense intersections

A nowhere dense set has closure with empty interior. A meager set is covered by countably many nowhere dense sets. A space of second category in itself is one whose whole carrier is not meager. This hypothesis guarantees **inhabitation** of a countable intersection of dense opens. In one direction use their nowhere dense complements. In the other use the dense open exteriors of the nowhere dense members of a proposed cover.

```rocq
Example meet_dense_opens {X} (T : Topology X) (h : second_category T)
  (G : ℕ → Subset X) (o : ∏ n, is_open T (G n)) (d : ∏ n, dense T (G n)) :
  inhabited (indexed_intersection G) := (second_category_iff T).1 h G o d.
```

To prove density one must reach every neighborhood. In a locally compact Hausdorff space, first fit a compact neighborhood inside the one being tested. Recursively choose smaller closed neighborhoods, meeting the successive dense opens. `nested_compact` restricts all these closed sets to the initial compact member and applies the finite intersection property there. Thus `locally_compact_baire` needs a rule selecting closed stages after the initial step. It never requires simultaneous selection of compactness proofs.
