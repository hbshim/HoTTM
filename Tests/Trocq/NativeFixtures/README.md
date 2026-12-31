# Native transfer regressions

These clients adapt the [Trocq unit and inductive tests](https://github.com/rocq-community/trocq/tree/6535cc65386464058f1848a8302971f93dfeb5c8/tests).
The two lists preserve their compilation order. The four inductive clients use native derivation and retain the original mathematical judgments.
Three open examples (`unit_n`, `unit_comm1` and `unit_comm2`) bind the missing operations as local inputs and abort the original open goals.
No result is admitted. The [eleven examples](../Examples) preserve the existing adapted mathematical clients.

[StockInductives.v.in](StockInductives.v.in) supplies the binary relations, template bounds and recursive transfer for the [optional interoperability test](../check-native-interop.py). Only that separate client imports Corelib. It is outside the two inventories used by the isolation check.

See [the license and provenance](../../../Infra/Transfer/README.md).
