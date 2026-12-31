# Native transfer theory

These are the Gallina inputs of the native `Trocq` library. The [source generator](../../tools/native-transfer.py) uses [the two directional class orders](../plugin/trocq_class.ml) and [the paired rules](../plugin/trocq_generate.ml) to fill the marked declarations in the six templates. The resulting theory has 27 modules. Its mathematical prerequisites are the HoTTM prefix through equivalences and [the pointwise vocabulary](../TrocqPointwise.v). The [native build guide](../../docs/native-trocq.md) gives compilation and verification commands.

## Sources and modifications

This adaptation of Trocq by Cyril Cohen, Enzo Crance and Assia Mahboubi, copyright Inria & MERCE and the holders identified in the individual files, retains the upstream copyright notices, [authors](AUTHORS), [GNU LGPL version 3](LICENSE) and [incorporated GNU GPL version 3](../../docs/licenses/GNU-GPL-3.0.txt). The upstream revision is [6535cc6](https://github.com/rocq-community/trocq/commit/6535cc65386464058f1848a8302971f93dfeb5c8).

The HoTTM adaptation through 13 December 2026 replaced the external HoTT backend with HoTTM’s foundation. The import at `d73777e` and the function extensionality changes imported at `fe13a98` record its provenance. The earlier two-equality development is at `8477ec3`.

| Adapted material | Changes retained in HoTTM |
| --- | --- |
| [Notation](HoTTNotations.v), [hierarchy](Hierarchy.v.in), [graph constructions](Common.v) and [path lemmas](Param_lemmas.v) | Use native equality, transport, dependent pairs, graph induction and equivalence witnesses. Weakening preserves the underlying relation. |
| [Function witnesses](Stdlib.v), [arrows](Param_arrow.v.in) and [dependent products](Param_forall.v.in) | Use concrete function extensionality, evaluation and the beta witness for Map4 coherence. |
| [Universe rules](Param_Type.v.in) and [dispatch](Param.v.in) | Strong rules take explicit witnesses for full relations. Weak rules retain the sort dispatcher. HoTTM added [TypeWitness](TypeWitness.v) and [RelPaths](RelPaths.v) for decoding, encoding and the two section laws. |
| [Datatype relations](generic/) and [derivation](../plugin/trocq_inductive.ml) | Use native path squares, composition with its witness, dependent pairs, constructor injection, transport and split inverses. Relations and constructor witnesses use independent universe instances. Indexed vectors have an explicit action. |
| [Examples](../../Tests/Trocq/Examples) and [regressions](../../Tests/Trocq/NativeFixtures/README.md) | Adapt the proofs to Ltac2, use HoTTM inverses in the list, option and induction examples, and check polymorphic registration and recursive coherence. |

On 29 December 2026 the native adaptation separated the mathematical inputs from the Elpi generators.

- The files from `std` live here. The elementary directional maps and proof terms in [Hierarchy](Hierarchy.v.in), [arrows](Param_arrow.v.in), [products](Param_forall.v.in), [types](Param_Type.v.in) and [propositions](Param_Prop.v.in) remain Gallina. The generator builds the paired classes, projections, identities and [dispatch](Param.v.in). [Relation paths](RelPaths.v) retain the public order of the two universe arguments.
- The files from `generic` live in [generic](generic/). The native command derives the binary relation, its two actions, the directional map packages, the section laws and the 36 paired lifts. The [successor comparison](generic/Param_nat.v) supplies the indexed [vector action](generic/Param_vector.v). [Param_native.v](Param_native.v) assembles the public datatype modules.
- [Relnm.v](Relnm.v), [TrocqLtac2.v](TrocqLtac2.v) and [Trocq.v](Trocq.v) expose the native derivation, tactic and registration interfaces. The public import re-exports `Relnm`. The native [registry](../plugin/trocq_registry.ml) checks polymorphic witnesses and stores references. The [translator](../plugin/trocq_translate.ml) instantiates them at each use, chooses weakenings and applies the reverse map to goals or the forward map to hypotheses.

On 29 December 2026 the stock datatype fixture was separated from the former generator. Its [native script](../../Tests/Trocq/NativeFixtures/StockInductives.v.in) retains the supplied binary relations and their clients. Only this optional interoperability test loads the stock datatypes. The earlier implementation and complete modification record are recoverable in HoTTM’s Git history at `718da4b82aa65e0efa0730583a21dbc28060d9c6`.

## Mathematical Components examples

The four original examples remain available at the upstream revision. Compare the [native arithmetic applications](../../Tests/Integration/ModularTransfer.v) with [Vector_tuple](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/examples/std/Vector_tuple.v), [int_to_Zp](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/examples/std/int_to_Zp.v), [square_and_cube_mod7](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/examples/std/square_and_cube_mod7.v), [flt3_step](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/examples/std/flt3_step.v).

The directional witnesses use flat structures. A strength-zero witness is an
empty datum in the least predicative universe. The 36 relation packages need
primitive projections for judgmental eta. Their [private generator](../plugin/trocq_ua_command.mlg)
constructs a fixed declaration only inside the matching module of
`Trocq.Hierarchy` for one of the 36 known classes.
The mathematical grammar stays active. `MapM_Prop` relates the carriers of
bundled propositions. [Universe contracts](../../docs/native-trocq.md#native-rule-signatures)
