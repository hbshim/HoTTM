# Infrastructure in the foundation

An ordinary mathematical file obtains the complete environment with `From HoTTM Require Import Foundation.` The stage numbers below follow the [foundational dependency order](../Foundation/Dependencies.md). The native plugins compile independently. Their commands become available at the stage that supplies the mathematics they use.

| Stage | Files | Role |
| --- | --- | --- |
| 1 · before notation | [Tactics/All.v](Tactics/All.v), [Tactics/dune](Tactics/dune) | The first stage exports the elementary Ltac2 tactics. They look up their mathematical rules when invoked. |
| 1 · shared tactic code | [TacticEnv.v](Tactics/TacticEnv.v), [Concat.v](Tactics/Concat.v) | Look up declarations in the current proof environment and manipulate words of equalities. |
| 1 · equality | [refl](Tactics/refl.v), [lhs](Tactics/lhs.v), [rhs](Tactics/rhs.v), [inverse](Tactics/inverse.v), [eq_elim](Tactics/eq_elim.v) | Reflexivity, intermediate endpoints, inversion and equality elimination. |
| 1 · equality composition | [cancel_concat](Tactics/cancel_concat.v), [simplify_concat](Tactics/simplify_concat.v) | Cancel or simplify composites and preview the result. |
| 1 · other elementary tactics | [construct](Tactics/construct.v), [contradiction](Tactics/contradiction.v), [pathelim](Tactics/pathelim.v), [sig_eq_elim](Tactics/sig_eq_elim.v), [ua](Tactics/ua.v) | Constructor goals, empty elimination, equivalence induction, equality of dependent pairs and univalence. |
| 3 · BasicTypes | [prod_inductive_namespace.mlg](plugin/prod_inductive_namespace.mlg), [predicate_command.mlg](plugin/predicate_command.mlg), [derive_inductive_predicates.ml](plugin/derive_inductive_predicates.ml) | `HoTTM.predicates` provides `Prod Inductive` and the three `Derive` commands. Field families can use dependent pairs and the unit type here. |
| 4 · after BasicTypes | [Datatypes.v](Datatypes.v) | The option type used for partial numeral conversions. |
| 5 · before Equality | [RocqNumberBridge.v](RocqNumberBridge.v) | Decimal and hexadecimal digit strings, their operations and Rocq literal conversions for ℕ. |
| 15 · after Equivalence | [TrocqBridge.v](TrocqBridge.v) | Register HoTTM witnesses and expose Trocq transfer using the foundational equality. |
| 15 · native commands | [trocq_ua_command.mlg](plugin/trocq_ua_command.mlg), [trocq_equivalence_companion.ml](plugin/trocq_equivalence_companion.ml), [trocq_companion_registry.ml](plugin/trocq_companion_registry.ml) | `HoTTM.ua` extracts the equivalence underlying a transparent univalent equality and registers it for transfer. |
| 25 · FreeEqGrpd | [elim](Tactics/elim.v) | Introduce graph elimination once the free equality groupoid eliminators have been declared. |
| 26 · after FreeEqGrpd | [TrocqHITTranslation.v](TrocqHITTranslation.v) | Elpi translates a higher inductive signature into a free equality groupoid presentation and generates elimination and computation rules. [BasicHigherInductiveTypes.v](../Foundation/BasicHigherInductiveTypes.v) uses the command at stage 27. |
| 26 · native commands | [hit_command.mlg](plugin/hit_command.mlg), [hit_syntax.ml](plugin/hit_syntax.ml), [hit_declare.ml](plugin/hit_declare.ml) | `HoTTM.hits` parses a signature and invokes the translator for `Higher Inductive` and `Higher Inductive?`. |
| Native build | [plugin/dune](plugin/dune) | Builds the three independently loadable Rocq plugins. |
| Optional editor support | [hottm-pg.el](emacs/hottm-pg.el), [hottm-pg-dune-top](emacs/hottm-pg-dune-top), [editor guide](emacs/README.md) | Proof General editing and a launcher for Dune-managed Rocq sessions. Emacs is outside the mathematical build. |

Source notices and licenses are listed in the [project license guide](../LICENSE.md). The [Rocq license text](LICENSE) accompanies the derived numeral code.
