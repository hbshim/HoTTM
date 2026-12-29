# 7 General topology · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Real analysis](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md) · [Metric spaces →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md)

## 7.1 Open sets and local tests

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#71-open-sets-and-local-tests)

[`basis_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Bases.v#L52) Declare unions of basic opens to be open under the basis laws.

```text
basis_topology :
  ∏ {X J : Type} (B : J → Subset X),
  (∏ x : X, exists_merely (λ i : J ↦ B i x))
  → (∏ (i j : J) (x : X), B i x → B j x → basic_neighborhood B x (B i ∩ B j))
    → Topology X
```

[`interior`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L9) All open parts of a set together. The predicate can live one universe higher.

```text
interior :
  ∏ {X : Type}, Topology X → Subset X → Subset X
```

[`interior_greatest`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L16) Every open part lies inside the interior.

```text
interior_greatest :
  ∏ {X : Type} (T : Topology X) {U A : Subset X},
  Topology.is_open T U → U ⊆ A → U ⊆ interior T A
```

[`interior_idempotent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L28) Taking the interior again adds nothing.

```text
interior_idempotent :
  ∏ {X : Type} (T : Topology X) (A : Subset X),
  interior T (interior T A) = interior T A
```

[`closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L208) Intersect all closed supersets.

```text
closure :
  ∏ {X : Type}, Topology X → Subset X → Subset X
```

[`closure_neighborhood`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Operators.v#L186) No neighborhood of a closure point is disjoint from the set.

```text
closure_neighborhood :
  ∏ {X : Type} (T : Topology X) (A : Subset X) (x : X),
  closure T A x ↔ (∏ N : Subset X, neighborhood T x N → N ∩ A ⊆ empty → 0)
```

## 7.2 Maps and constructions

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/constructions.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#72-maps-and-constructions)

[`continuity_at_points`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v#L13) Continuity can be checked pointwise.

```text
continuity_at_points :
  ∏ {X Y : Type} (T : Topology X) (S : Topology Y) (f : X → Y),
  continuous T S f ↔ (∏ x : X, continuous_at T S f x)
```

[`binary_product_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Products.v#L31) Maps into a product are continuous exactly when both coordinates are.

```text
binary_product_universal :
  ∏ {X Y W : Type} (T : Topology X) (S : Topology Y) (R : Topology W)
  (f : W → X × Y),
  continuous R (binary_product T S) f
  ↔ continuous R T (Sig.pr1 ∘ f) × continuous R S (Sig.pr2 ∘ f)
```

[`quotient_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Quotients.v#L12) Test a map out of a quotient before passage to the quotient.

```text
quotient_universal :
  ∏ {X Y Z : Type} {T : Topology X} {S : Topology Y} {R : Topology Z} {f : X → Y},
  is_quotient_map T S f → ∏ g : Y → Z, continuous S R g ↔ continuous T R (g ∘ f)
```

[`inverse_limit_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L38) Compatible continuous coordinates give a map to the inverse limit.

```text
inverse_limit_universal :
  ∏ {J : Category} (F : Functor J Top),
  is_limit F topological_spaces_have_hom_sets (inverse_limit_cone F)
```

[`forget_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L58) The forgetful functor to sets preserves limits of spaces.

```text
forget_limit :
  ∏ {J : Category} (F : Functor J Top) (l : cones F),
  is_limit F topological_spaces_have_hom_sets l
  → is_limit (Functoriality.compose underlying_set_functor F)
      set_category_has_hom_sets (map_cone underlying_set_functor l)
```

[`Homeomorphism.Homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v#L97) An equivalence of carriers continuous in both directions.

```text
Homeomorphism.Homeomorphism :
  ∏ {X Y : Type}, Topology X → Topology Y → Type
```

[`homeomorphism_iff_opens`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Homeomorphisms.v#L50) A carrier equivalence is a homeomorphism exactly when inverse image preserves and reflects openness.

```text
homeomorphism_iff_opens :
  ∏ {X Y : Type} (T : Topology X) (S : Topology Y) (e : X ≃ Y),
  continuous T S e × continuous S T (Equiv.inverse e)
  ↔ (∏ U : Subset X, Topology.is_open T U ↔ Topology.is_open S (direct_image e U))
```

[`homeomorphism_iff_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Homeomorphisms.v#L109) Equivalently, transport commutes with closure.

```text
homeomorphism_iff_closure :
  ∏ {X Y : Type} (T : Topology X) (S : Topology Y) (e : X ≃ Y),
  continuous T S e × continuous S T (Equiv.inverse e)
  ↔ (∏ A : Subset X, direct_image e (closure T A) = closure S (direct_image e A))
```

[`homeomorphism_space_eq`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v#L88) A homeomorphism identifies the bundled spaces by equality.

```text
homeomorphism_space_eq :
  ∏ {X Y : TopologicalSpace},
  Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y) → X = Y
```

[`space_eq_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v#L98) Transport along an equality of spaces supplies a homeomorphism.

```text
space_eq_homeomorphism :
  ∏ {X Y : TopologicalSpace},
  X = Y → Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y)
```

[`discrete_space_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v#L61) Discrete is left adjoint to forgetting topology. Every map out of a discrete space is continuous.

```text
discrete_space_adjunction :
  Adjunction discrete_space_functor underlying_set_functor
```

[`indiscrete_space_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v#L91) Indiscrete is right adjoint. Every map into an indiscrete space is continuous.

```text
indiscrete_space_adjunction :
  Adjunction underlying_set_functor indiscrete_space_functor
```

Compare [cones and compatible tuples](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#24-limits-and-kernels).

## 7.3 Convergence and separation

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#73-convergence-and-separation)

[`filter_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L70) Test continuity at a point with convergent filters.

```text
filter_continuity :
  ∏ {X Y : Type} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X),
  continuous_at T S f x
  ↔ (∏ F : Filter X, filter_limit T F x → filter_limit S (map_filter f F) (f x))
```

[`net_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Nets.v#L179) Continuity at a point amounts to preserving convergence of nets to it.

```text
net_continuity :
  ∏ {X Y : Type} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X),
  continuous_at T S f x
  ↔ (∏ (J : Type) (D : Direction J) (p : J → X),
     net_limit T D p x → net_limit S D (f ∘ p) (f x))
```

[`first_countable_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Sequences.v#L60) Recover closure by sequences with a countable local base and samples.

```text
first_countable_closure :
  ∏ {X : Type} {T : Topology X},
  first_countable T
  → ∏ A : Subset X, samples_traces A → closure T A ⊆ sequential_closure T A
```

[`net_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Separation.v#L99) A Hausdorff space separates distinct candidates for a limit.

```text
net_unique :
  ∏ {X : Type},
  is_set X
  → ∏ {T : Topology X},
    hausdorff T
    → ∏ {J : Type} (D : Direction J) (p : J → X) (x y : X),
      net_limit T D p x → net_limit T D p y → x = y
```

[`dense_agreement`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Separation.v#L140) Continuous maps into a Hausdorff space agree everywhere if they agree on a dense subset.

```text
dense_agreement :
  ∏ {X Y : Type},
  is_set Y
  → ∏ {T : Topology X} {S : Topology Y},
    hausdorff S
    → ∏ {f g : X → Y},
      continuous T S f
      → continuous T S g
        → ∏ {A : Subset X}, dense T A → (∏ x : X, A x → f x = g x) → f = g
```

[`dense_epimorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L67) Dense image implies epimorphism among Hausdorff spaces.

```text
dense_epimorphism :
  ∏ {X Y : hausdorff_spaces} (f : continuous_maps X Y),
  dense_range (HausdorffSpace.topology Y) f → is_epimorphism f
```

[`extension_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactifications.v#L13) Continuous extensions from dense image into a Hausdorff set agree.

```text
extension_unique :
  ∏ {X Y Z : Type} {S : Topology Y} {R : Topology Z} {f : X → Y},
  is_set Z
  → dense_range S f
    → hausdorff R
      → ∏ {p q : Y → Z}, continuous S R p → continuous S R q → p ∘ f ∼ q ∘ f → p = q
```

## 7.4 Compactness and connectedness

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#74-compactness-and-connectedness)

[`compact_image`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L39) A continuous image of a compact subset is compact.

```text
compact_image :
  ∏ {X Y : Type} {T : Topology X} {S : Topology Y} {f : X → Y},
  continuous T S f → ∏ {A : Subset X}, compact T A → compact S (direct_image f A)
```

[`compact_closed`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactSubsets.v#L50) A compact subset of a Hausdorff space is closed.

```text
compact_closed :
  ∏ {X : Type} {T : Topology X},
  hausdorff T → ∏ {A : Subset X}, compact T A → closed T A
```

[`compact_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L206) Compact Hausdorff factors with set carriers. Supply ultrafilter extensions on the product.

```text
compact_product :
  ∏ {J : Type} {Y : J → Type} (S : ∏ j : J, Topology (Y j)),
  (∏ j : J, is_set (Y j))
  → (∏ j : J, hausdorff (S j))
    → (∏ j : J, compact_space (S j))
      → (∏ F : Filter (∏ j : J, Y j),
         exists_merely (λ G : Filter (∏ j : J, Y j) ↦ finer F G × ultrafilter G))
        → compact_space (product_topology S)
```

[`one_point_compactification`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactifications.v#L127) Add the point at infinity to a noncompact locally compact Hausdorff space.

```text
one_point_compactification :
  ∏ {X : Type} (T : Topology X),
  hausdorff T
  → locally_compact T
    → (compact_space T → 0) → compactification T (one_point T) Sum.inl
```

[`connected_image`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Connectedness.v#L20) A continuous map preserves connectedness.

```text
connected_image :
  ∏ {X Y : Type} {T : Topology X} {S : Topology Y} {f : X → Y},
  continuous T S f → ∏ {A : Subset X}, connected T A → connected S (direct_image f A)
```

[`connected_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Connectedness.v#L62) Passing to the closure preserves connectedness.

```text
connected_closure :
  ∏ {X : Type} {T : Topology X} {A : Subset X},
  connected T A → connected T (closure T A)
```

[`compact_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactSubsets.v#L70) A continuous equivalence from compact to Hausdorff has continuous inverse.

```text
compact_homeomorphism :
  ∏ {X Y : Type} {T : Topology X} {S : Topology Y},
  compact_space T → hausdorff S → ∏ e : X ≃ Y, continuous T S e → Homeomorphism T S
```

[`compact_filter`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L102) On a compact space every filter has a cluster point, merely.

```text
compact_filter :
  ∏ {X : Type} {T : Topology X}, compact_space T → filter_compact T
```

[`ultrafilter`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L190) For every subset choose membership of it or its complement.

```text
ultrafilter :
  ∏ {X : Type}, Filter X → Type
```

[`ultra_cluster_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L225) A cluster point of an ultrafilter is a limit.

```text
ultra_cluster_limit :
  ∏ {X : Type} {T : Topology X} {F : Filter X},
  ultrafilter F → ∏ {x : X}, filter_cluster T F x → filter_limit T F x
```

[`compact_ultra`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L161) Every ultrafilter on a compact space converges, with mere existence of a limit.

```text
compact_ultra :
  ∏ {X : Type} {T : Topology X}, compact_space T → ultra_compact T
```

[`ultra_to_compact`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L168) Conversely, assume every filter admits an ultrafilter refinement.

```text
ultra_to_compact :
  ∏ {X : Type} {T : Topology X},
  ultra_compact T
  → (∏ F : Filter X, exists_merely (λ G : Filter X ↦ finer F G × ultrafilter G))
    → compact_space T
```

[`universal_compactification`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L82) A universal arrow to the inclusion of compact Hausdorff spaces. No existence assertion.

```text
universal_compactification :
  ∏ {X : TopologicalSpace} {K : CompactHausdorffSpace},
  continuous_maps X (forget_compact K) → Type
```

[`unique_extension`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L86) A map into a compact Hausdorff space extends uniquely across the universal arrow.

```text
unique_extension :
  ∏ {X : TopologicalSpace} {K : CompactHausdorffSpace}
  (i : continuous_maps X (forget_compact K)),
  universal_compactification i
  → ∏ (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)),
    PtEq.is_contractible
      (∑ g : continuous_maps (forget_compact K) (forget_compact Y), (g ∘ i)%cat = f)
```

[`universal_of_extensions`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L94) For a dense map into a compact Hausdorff space, mere extension into every such target suffices for universality.

```text
universal_of_extensions :
  ∏ {X : TopologicalSpace} {K : CompactHausdorffSpace}
  (i : continuous_maps X (forget_compact K)),
  dense_range (TopologicalSpace.topology (forget_compact K)) i
  → (∏ (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)),
     exists_merely
       (λ g : continuous_maps (forget_compact K) (forget_compact Y) ↦ g ∘ i ∼ f))
    → universal_compactification i
```

## 7.5 Uniformity and function spaces

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md#75-uniformity-and-function-spaces)

[`uniform_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Uniformities.v#L70) Take sections of entourages as neighborhoods.

```text
uniform_topology :
  ∏ {X : Type}, Uniformity X → Topology X
```

[`compact_uniform_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Uniformities.v#L146) Compactness upgrades continuity to uniform continuity.

```text
compact_uniform_continuity :
  ∏ {X Y : Type} {D : Uniformity X} {E : Uniformity Y},
  compact_space (uniform_topology D)
  → ∏ {f : X → Y},
    continuous (uniform_topology D) (uniform_topology E) f
    → uniformly_continuous D E f
```

[`compact_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L51) Compactness gives every Cauchy filter a limit.

```text
compact_complete :
  ∏ {X : Type} {D : Uniformity X}, compact_space (uniform_topology D) → complete D
```

[`compact_open`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactOpen.v#L11) Use compact tests in the source and open sets in the target.

```text
compact_open :
  ∏ {X Y I : Type}, Topology X → Topology Y → (I → X → Y) → Topology I
```

[`locally_compact_baire`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Baire.v#L157) Locally compact Hausdorff case, with the closed-stage selector.

```text
locally_compact_baire :
  ∏ {X : Type} {T : Topology X},
  locally_compact T
  → hausdorff T
    → (∏ V : Subset X,
       exists_merely (λ q : closed_stage T full ↦ q.1 ⊆ V)
       → ∑ q : closed_stage T full, q.1 ⊆ V)
      → baire T
```

[`totally_bounded`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L14) At each entourage scale finitely many balls cover the space.

```text
totally_bounded :
  ∏ {X : Type}, Uniformity X → Type
```

[`compact_totally_bounded`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L58) Compactness gives finite ball covers at every scale.

```text
compact_totally_bounded :
  ∏ {X : Type} {D : Uniformity X},
  compact_space (uniform_topology D) → totally_bounded D
```

[`totally_bounded_cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L86) On a totally bounded space every ultrafilter is Cauchy.

```text
totally_bounded_cauchy :
  ∏ {X : Type} {D : Uniformity X},
  totally_bounded D → ∏ {F : Filter X}, ultrafilter F → cauchy D F
```

[`complete_totally_bounded_compact`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L98) Completeness and total boundedness give compactness assuming ultrafilter refinements.

```text
complete_totally_bounded_compact :
  ∏ {X : Type} {D : Uniformity X},
  complete D
  → totally_bounded D
    → (∏ F : Filter X, exists_merely (λ G : Filter X ↦ finer F G × ultrafilter G))
      → compact_space (uniform_topology D)
```

[`complete_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L139) A product of complete separated uniform spaces with set carriers is complete.

```text
complete_product :
  ∏ {J : Type} {Y : J → Type} (D : ∏ j : J, Uniformity (Y j)),
  (∏ j : J, complete (D j))
  → (∏ j : J, is_set (Y j))
    → (∏ j : J, uniform_separated (D j)) → complete (product_uniformity D)
```

See [metric uniformity](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md) and [function spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md)
