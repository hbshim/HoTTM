# Native transfer theory

These are the Gallina inputs of the native `Trocq` library. The [source generator](../../tools/native-transfer.py) uses [the two directional class orders](../plugin/trocq_class.ml) and [the paired rules](../plugin/trocq_generate.ml) to fill the marked declarations in the six templates. The resulting theory has 27 modules. Its mathematical prerequisites are the HoTTM prefix through equivalences and [the pointwise vocabulary](../TrocqPointwise.v). The [native build guide](../../docs/native-trocq.md) gives compilation and verification commands.

## Sources and modifications

This adaptation of Trocq by Cyril Cohen, Enzo Crance and Assia Mahboubi retains the upstream copyright notices, [authors](AUTHORS), [GNU LGPL version 3](LICENSE) and [incorporated GNU GPL version 3](../../docs/licenses/GNU-GPL-3.0.txt). The upstream revision is [6535cc6](https://github.com/rocq-community/trocq/commit/6535cc65386464058f1848a8302971f93dfeb5c8). The earlier HoTTM adaptation supplied native equality, the datatype vocabulary, function extensionality and the explicit univalence witnesses. Its [modification record](../../vendor/trocq/MODIFICATIONS.md) accompanies the comparison source.

On 29 December 2026 the native adaptation separated the mathematical inputs from the Elpi generators.

- The files from `std` live here. The elementary directional maps and proof terms in [Hierarchy](Hierarchy.v.in), [arrows](Param_arrow.v.in), [products](Param_forall.v.in), [types](Param_Type.v.in) and [propositions](Param_Prop.v.in) remain Gallina. The generator builds the paired classes, projections, identities and [dispatch](Param.v.in). [Relation paths](RelPaths.v) retain the public order of the two universe arguments.
- The files from `generic` live in [generic](generic/). The native command derives the binary relation, its two actions, the directional map packages, the section laws and the 36 paired lifts. The [successor comparison](generic/Param_nat.v) supplies the indexed [vector action](generic/Param_vector.v). [Param_native.v](Param_native.v) assembles the public datatype modules.
- [Relnm.v](Relnm.v), [TrocqLtac2.v](TrocqLtac2.v) and [Trocq.v](Trocq.v) expose the native derivation, tactic and registration interfaces. The comparison build keeps its own logical root in a separate installation.
