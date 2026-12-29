# 7 General topology

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Real analysis](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md) · [Metric spaces →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md)

## 7.1 Open sets and local tests

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#71-open-sets-and-local-tests)

[`basis_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Bases.v#L52) Declare unions of basic opens to be open under the basis laws.

[`interior`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L9) All open parts of a set together. The predicate can live one universe higher.

[`interior_greatest`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L16) Every open part lies inside the interior.

[`interior_idempotent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L28) Taking the interior again adds nothing.

[`closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v#L208) Intersect all closed supersets.

[`closure_neighborhood`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Operators.v#L186) No neighborhood of a closure point is disjoint from the set.

## 7.2 Maps and constructions

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/constructions.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#72-maps-and-constructions)

[`continuity_at_points`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v#L13) Continuity can be checked pointwise.

[`binary_product_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Products.v#L31) Maps into a product are continuous exactly when both coordinates are.

[`quotient_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Quotients.v#L12) Test a map out of a quotient before passage to the quotient.

[`inverse_limit_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L38) Compatible continuous coordinates give a map to the inverse limit.

[`forget_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L58) The forgetful functor to sets preserves limits of spaces.

[`Homeomorphism.Homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v#L97) An equivalence of carriers continuous in both directions.

[`homeomorphism_iff_opens`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Homeomorphisms.v#L50) A carrier equivalence is a homeomorphism exactly when inverse image preserves and reflects openness.

[`homeomorphism_iff_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Homeomorphisms.v#L109) Equivalently, transport commutes with closure.

[`homeomorphism_space_eq`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v#L88) A homeomorphism identifies the bundled spaces by equality.

[`space_eq_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v#L98) Transport along an equality of spaces supplies a homeomorphism.

[`discrete_space_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v#L61) Discrete is left adjoint to forgetting topology. Every map out of a discrete space is continuous.

[`indiscrete_space_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v#L91) Indiscrete is right adjoint. Every map into an indiscrete space is continuous.

Compare [cones and compatible tuples](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#24-limits-and-kernels).

## 7.3 Convergence and separation

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#73-convergence-and-separation)

[`filter_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L70) Test continuity at a point with convergent filters.

[`net_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Nets.v#L179) Continuity at a point amounts to preserving convergence of nets to it.

[`first_countable_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Sequences.v#L60) Recover closure by sequences with a countable local base and samples.

[`net_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Separation.v#L99) A Hausdorff space separates distinct candidates for a limit.

[`dense_agreement`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Separation.v#L140) Continuous maps into a Hausdorff space agree everywhere if they agree on a dense subset.

[`dense_epimorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L67) Dense image implies epimorphism among Hausdorff spaces.

[`extension_unique`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactifications.v#L13) Continuous extensions from dense image into a Hausdorff set agree.

## 7.4 Compactness and connectedness

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#74-compactness-and-connectedness)

[`compact_image`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L39) A continuous image of a compact subset is compact.

[`compact_closed`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactSubsets.v#L50) A compact subset of a Hausdorff space is closed.

[`compact_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L206) Compact Hausdorff factors with set carriers. Supply ultrafilter extensions on the product.

[`one_point_compactification`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactifications.v#L127) Add the point at infinity to a noncompact locally compact Hausdorff space.

[`connected_image`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Connectedness.v#L20) A continuous map preserves connectedness.

[`connected_closure`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Connectedness.v#L62) Passing to the closure preserves connectedness.

[`compact_homeomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactSubsets.v#L70) A continuous equivalence from compact to Hausdorff has continuous inverse.

[`compact_filter`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L102) On a compact space every filter has a cluster point, merely.

[`ultrafilter`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L190) For every subset choose membership of it or its complement.

[`ultra_cluster_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v#L225) A cluster point of an ultrafilter is a limit.

[`compact_ultra`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L161) Every ultrafilter on a compact space converges, with mere existence of a limit.

[`ultra_to_compact`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Compactness.v#L168) Conversely, assume every filter admits an ultrafilter refinement.

[`universal_compactification`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L82) A universal arrow to the inclusion of compact Hausdorff spaces. No existence assertion.

[`unique_extension`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L86) A map into a compact Hausdorff space extends uniquely across the universal arrow.

[`universal_of_extensions`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v#L94) For a dense map into a compact Hausdorff space, mere extension into every such target suffices for universality.

## 7.5 Uniformity and function spaces

[Reference](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#75-uniformity-and-function-spaces)

[`uniform_topology`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Uniformities.v#L70) Take sections of entourages as neighborhoods.

[`compact_uniform_continuity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Uniformities.v#L146) Compactness upgrades continuity to uniform continuity.

[`compact_complete`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L51) Compactness gives every Cauchy filter a limit.

[`compact_open`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/CompactOpen.v#L11) Use compact tests in the source and open sets in the target.

[`locally_compact_baire`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Baire.v#L157) Locally compact Hausdorff case, with the closed-stage selector.

[`totally_bounded`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L14) At each entourage scale finitely many balls cover the space.

[`compact_totally_bounded`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L58) Compactness gives finite ball covers at every scale.

[`totally_bounded_cauchy`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L86) On a totally bounded space every ultrafilter is Cauchy.

[`complete_totally_bounded_compact`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L98) Completeness and total boundedness give compactness assuming ultrafilter refinements.

[`complete_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Completeness.v#L139) A product of complete separated uniform spaces with set carriers is complete.

See [metric uniformity](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md) and [function spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md)
