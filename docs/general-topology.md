# General topology

General topology is an experimental part of HoTTM. The constructions and their interfaces evolve together with the foundation. This guide describes the sources at the same revision.

```coq
From HoTTM.Mathematics Require Import GeneralTopology.
Local Open Scope subset_scope.
```

A `Topology X` specifies which predicates on `X` are open. A `TopologicalSpace` bundles a carrier, its sethood proof and its topology. The unbundled API lets several topologies share one carrier. `subset_ext` turns mutual inclusion into equality of subsets. `topology_ext` does the same for compatible topologies. [Subsets](../Mathematics/Subsets.v) · [Spaces](../Mathematics/Topology/Spaces.v)

| Construction | Entry points |
| --- | --- |
| Open sets, closed sets and neighborhoods | `topology_of_open_family`, `topology_of_closed_family`, `open_union`, `neighborhood`, `topology_of_neighborhoods` |
| Interior, closure and boundary | `InteriorOn`, `interior`, `in_closure`, `closure_as_intersection`, `boundary`, `topology_of_interior`, `topology_of_closure` |
| Bases and subbases | `is_basis`, `basis_topology`, `generated_topology`, `is_neighborhood_base`, `product_neighborhood_base` |
| Continuity, subspaces and embeddings | `continuous`, `continuity_at_points`, `subspace`, `relative_open_trace`, `embedding`, `Homeomorphism` |
| Weak topologies and products | `initial_topology`, `initial_universal`, `product_universal`, `finite_product_box`, `evaluation_embedding` |
| Quotients and attachments | `final_topology`, `quotient_universal`, `decomposition_topology`, `identification_space`, `sum_space`, `attached_space` |

`Subset@{x p} X` takes independent universes for the carrier and membership. Quantifying over all open or closed subsets can raise the membership universe. `InteriorOn T` specifies an operation on subsets of a fixed space, with `interior I A x ↔ neighborhood T x A`. It supplies small representatives for those predicates. [`InteriorOperator X`](../Mathematics/Topology/Operators.v) starts with the carrier and operator laws, from which one constructs a topology. Constructors accept a suitable indexed basis, existing `Small` witnesses or decisions. The discrete interior computes to the identity. The predicate `in_closure T A x` expresses membership of `x` in the intersection of all small closed supersets of `A`. The endomorphism `closure I` computes by complement and interior. The classical theorem `closure_as_intersection` uses `dne` to identify the two membership propositions. On a discrete space the two formulas give `A x` and `¬¬ A x`, respectively. [Interior and closure](../Mathematics/Topology/Interior.v) · [Neighborhoods](../Mathematics/Topology/Neighborhoods.v)

Given `h : f ∼ g` and `c : continuous T S f`, [`continuous_of_pt_eq h c`](../Mathematics/Topology/Maps.v) transports continuity along the function equality obtained by function extensionality. Its hypothesis gives equality at every input. A continuous deformation between two maps would be a different hypothesis.

Use `final_universal` to test a map out of a quotient and `product_universal` to test a map into a product. Openness for the final topology reduces to openness of a preimage. The forward map from the quotient by the fibers of a surjection computes to that surjection on representatives. The predicate descended by `attached_subset` computes on both summands. [Maps](../Mathematics/Topology/Maps.v) · [Quotients](../Mathematics/Topology/Quotients.v) · [Computation checks](../Tests/Integration/GeneralTopology.v)

A homeomorphism identifies the types of open sets. The equivalence sends an open set to its direct image, and continuity of the inverse proves this image open. The equality `homeomorphism_open_sets_identity` permits substitution in families of open sets. The proof of `inverse_continuous_iff_open` rewrites the direct image as the inverse map’s preimage. [Homeomorphisms](../Mathematics/Topology/Homeomorphisms.v)

For the attachment of a span, `Attaching.cocone` gives the compatibility of the two canonical maps along the attaching map. For the indexed product, continuity into the product is detected by the projections. These are the two directions of the universal properties. [Attachment](../Mathematics/Topology/Attaching.v) · [Product topology](../Mathematics/Topology/Maps.v) · [Terminology](HoTTM-manual.md#colimits-limits-and-quotients)
