# Mathematical library

Use `From HoTTM Require Import Foundation.` for the mathematical environment and `From HoTTM.Mathematics Require Import ModuleName.` for a further subject. [Foundational order](../Foundation/Dependencies.md)

| Subject | Modules | Entry points |
| --- | --- | --- |
| Maps and equality algebra | MapRelations, PathAlgebra, Transport, HigherEquality | `pointwise`, `transport_eq_equiv`, `transport_section_value` |
| Equivalences and identity families | EquivalenceAlgebra, EquivalenceIdentity, IdentityFamilies | `equalities_to_point_are_contractible`, `equiv_eq_equiv_map_eq`, `lift_eq_between_maps_boundary` |
| Sums, products and sections | DependentSums, Products, FunctionSpaces | `sigma_reindex`, `pair_eq_of_components`, `truncated_product` |
| Truncation and decidability | TruncationLevels, Decidability, Propositions, SetsAndEmbeddings, DecidablePropositions, TruncatedTypes | `index_nat`, `stable_decidable`, `dec_prop_bool_equiv`, `truncated_type_eq_equiv` |
| Families and universes | UnivalentFamilies, SmallTypes, FamiliesAndBundles, UniverseSymmetries | `transport_family_ua`, `small_sigma`, `family_bundle_equiv`, `type_component` |
| Higher inductive types | Spheres, QuiverRealizations, Coequalizers, Pushouts, SequentialColimits, QuotientClasses | `circle_maps_equiv`, `Coequalizers.family`, `Pushouts.family`, `SequentialColimits.maps_equiv`, `iterate_stage`, `quotient_class` |

The fibre of a projection recovers the indexed object. The total family of fibres of a map recovers its domain. The explicit equivalences `fiber_projection` and `total_fibers` use `Fiber.projection` and `Fiber.decomposition` from base change, so the inverse laws are proved once. [Base change](../Foundation/PointwiseEquality.v) · [Dependent sums](../Mathematics/DependentSums.v)

For `p : x = y`, the forward map of `transport_eq_equiv P p u v` takes an equality at `x` to an equality at `y`. The inverse map goes the other way. Both compute to the identity on an arbitrary proof when `p` is reflexivity. For a family of maps, pass the boundary equality through `EqualitySquare.of_boundary` and `EqualitySquare.of_lift`. The chosen orientation is exposed by `IdentityFamilies.lift_eq_between_maps_boundary`. [Equality clients](../Tests/Integration/NativeMathematics.v)

For a descent datum, the family computes on point constructors. Transport along a generating edge applies its given equivalence. The quiver, coequalizer and pushout proofs compose `transport_compose`, the recursor's propositional computation rule, and `UnivalentFamilies.transport_ua`. Each factor can use its own universe instance. [Quiver realizations](../Mathematics/QuiverRealizations.v) · [Coequalizers](../Mathematics/Coequalizers.v) · [Pushouts](../Mathematics/Pushouts.v)

`small_sigma@{i j h}` takes the levels of the small representatives, the given types and a common upper bound. `locally_small@{i j h d}` gives the natural number counting iterations its own level `d`. Computing `index_nat@{i j}` produces a natural number at level `j` from a truncation index at `i`. The foundational predicate `truncated` takes its index at level `0`. [Small types](../Mathematics/SmallTypes.v) · [Truncation levels](../Mathematics/TruncationLevels.v)

For a sequence of types, a cocone in `B` supplies a map `φ n : X n → B` at each stage and an equality `φ n x = φ (Nat.succ n) (f n x)` for each transition. The equivalence `SequentialColimits.maps_equiv` sends this data to a map out of the colimit. Its inverse restricts a map `k` along `TypeSequence.incl` and records `ap k (TypeSequence.cocone n x)` as the compatibility of the restricted legs. The target may be any type. When it is a proposition, `SequentialColimits.maps_to_prop` needs only the stage maps. [Sequential colimits](../Mathematics/SequentialColimits.v)

Signed numeral readers return the native `option` exported from `RocqNumberBridge`, with constructors `Some` and `None`. Digit operations live in `HoTTM.Infra.RocqNumberBridge.DecimalDigits` and `HoTTM.Infra.RocqNumberBridge.HexadecimalDigits`. Qualify common names such as `digit_count` and `normalize_unsigned` when using both modules.

The experimental general topology development uses the native set quotients, propositional truncations and equivalences. Its public import, universe conventions and reduction rules are documented in the [general topology guide](general-topology.md).

## Source and attribution

The earlier comparison used the HoTT development team's Coq-HoTT sources at revision `ce212b6f423124d21020d7829b767b141234945f`. The module headers identify the corresponding upstream files. The library includes proofs adapted from the comparison and new implementations using HoTTM's equality, equivalence, cubical and higher inductive interfaces. The foundation, its tactics, the structure plugin and its generated predicates are HoTTM infrastructure. Source and binary redistributions of the BSD-licensed material are subject to the accompanying notice. [Pinned Coq-HoTT sources](https://github.com/HoTT/Coq-HoTT/tree/ce212b6f423124d21020d7829b767b141234945f/theories) · [BSD notice and conditions](licenses/Coq-HoTT.txt) · [Development team credits](licenses/Coq-HoTT-credits.txt)

The decimal and hexadecimal digit algorithms descend from the Coq Proof Assistant through Coq-HoTT. Their source carries the INRIA, CNRS and contributors notice and the GNU Lesser General Public License version 2.1. The corresponding HoTTM modules retain this attribution. [Digit algorithms](../Infra/RocqNumberBridge.v) · [LGPL text](licenses/Rocq-LGPL-2.1.txt)

The declaration index records the former qualified name, its current owner, provenance and the reason for each specialization. The two transport transpositions and the square presentation of a dependent equality are native constructions. The componentwise product equivalence and the bundle classifier retain proofs adapted through the earlier comparison. The digit modules carry their separate source notice. [Old-to-new declaration index](native-declarations.tsv)

The regression clients give typed witnesses for the comparison formulas expressed in the current interfaces. They can be compiled with `make integration`. [Computations and universes](../Tests/Integration/NativeMathematics.v) · [Former statements](../Tests/Integration/NativeReplacements.v)

Fixed-width words have two computational enumerations. In `binary_word_indices` the first bit selects a block of indices. In `little_endian_word_indices` the first bit has weight one. Reversing the tuple relates the conventions in every width. At width eight both enumerate `Fin 256`. [Word equivalences](../Mathematics/BinaryWords.v) · [Octet computations](../Tests/Integration/ModularTransfer.v)
