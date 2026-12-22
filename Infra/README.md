# Infrastructure in the foundation

An ordinary mathematical file obtains the complete environment with `From HoTTM Require Import Foundation.` The stage numbers below follow the [foundational dependency order](../Foundation/Dependencies.md). The native plugins compile independently. Their commands become available at the stage that supplies the mathematics they use.

The [Prod Inductive guide](../docs/ProdInductive.md) follows a loop through quivers, categories, groupoids and functors. It covers [notation in laws](../docs/ProdInductive.md#which-operation-does-a-law-use), [field predicates](../docs/ProdInductive.md#what-remains-to-be-supplied) and [checking the examples](../docs/ProdInductive.md#running-the-examples).

The ordinary categorical interface at [stage 33](../Foundation/Category.v) uses the structure predicates introduced at stage 3 and the equality and univalence infrastructure through stage 14.

| Stage | Files | Role |
| --- | --- | --- |
| 1 · before notation | [Tactics/All.v](Tactics/All.v), [Tactics/dune](Tactics/dune) | The first stage exports the elementary Ltac2 tactics. They look up their mathematical rules when invoked. |
| 1 · shared tactic code | [rewrite.v](Tactics/rewrite.v), [occurrence matching](plugin/hottm_rewrite.ml), [TacticEnv.v](Tactics/TacticEnv.v), [Concat.v](Tactics/Concat.v) | Substitute along synthetic equality, resolve declarations in the current proof environment and simplify composites of equalities. |
| 1 · equality | [refl](Tactics/refl.v), [lhs](Tactics/lhs.v), [rhs](Tactics/rhs.v), [inverse](Tactics/inverse.v), [eq_elim](Tactics/eq_elim.v) | Reflexivity, intermediate endpoints, inversion and equality elimination. |
| 1 · equality composition | [cancel_concat](Tactics/cancel_concat.v), [simplify_concat](Tactics/simplify_concat.v) | Cancel or simplify composites and preview the result. |
| 1 · other elementary tactics | [construct](Tactics/construct.v), [contradiction](Tactics/contradiction.v), [pathelim](Tactics/pathelim.v), [sig_eq_elim](Tactics/sig_eq_elim.v), [ua](Tactics/ua.v) | Constructor goals, empty elimination, equivalence induction, equality of dependent pairs and univalence. |
| 3 · BasicTypes | [prod_inductive_namespace.mlg](plugin/prod_inductive_namespace.mlg), [field lists](plugin/inherited_fields.ml), [structure inheritance](plugin/structure_inheritance.ml), [structure query](plugin/structure_query.ml), [structure literal parser](plugin/structure_literal.ml), [predicate_command.mlg](plugin/predicate_command.mlg), [derive_inductive_predicates.ml](plugin/derive_inductive_predicates.ml) | `HoTTM.predicates` provides `Prod Inductive`, [`Print Structure`](../docs/derive-predicates.md#naming-and-finding-inherited-fields) and the `Derive` commands. The common derivation registers literals for `Prod Inductive` and `Derive Structure Predicates`. Field families can use dependent pairs and the unit type here. |
| 4 · before Equality | [RocqNumberBridge.v](RocqNumberBridge.v) | Decimal and hexadecimal digit strings, their operations and Rocq literal conversions for ℕ. The signed readers return native `option`. The same unsigned digit folds read binary naturals. |
| 14 · after Equivalence | [TrocqBridge.v](TrocqBridge.v) | Register HoTTM witnesses, realize substitution along univalence using their maps, and expose relational transfer. |
| 14 · native commands | [trocq_ua_command.mlg](plugin/trocq_ua_command.mlg), [trocq_equivalence_companion.ml](plugin/trocq_equivalence_companion.ml), [trocq_companion_registry.ml](plugin/trocq_companion_registry.ml) | `HoTTM.ua` extracts the equivalence underlying a transparent univalent equality and registers it for transfer. |
| 24 · FreeEqGrpd | [elim](Tactics/elim.v) | Introduce quiver elimination once the free equality groupoid eliminators have been declared. |
| 25 · after FreeEqGrpd | [TrocqHITTranslation.v](TrocqHITTranslation.v) | Elpi translates a higher inductive signature into a free equality groupoid presentation and generates elimination and computation rules. [BasicHigherInductiveTypes.v](../Foundation/BasicHigherInductiveTypes.v) uses the command at stage 26. |
| 25 · native commands | [hit_command.mlg](plugin/hit_command.mlg), [hit_syntax.ml](plugin/hit_syntax.ml), [hit_declare.ml](plugin/hit_declare.ml) | `HoTTM.hits` parses a signature and invokes the translator for `Higher Inductive` and `Higher Inductive?`. |
| Native build | [plugin/dune](plugin/dune) | Builds the independently loadable Rocq plugins. |
| Optional editor support | [hottm-pg.el](emacs/hottm-pg.el), [guarded builds and replay](emacs/hottm-pg-build.el), [discovery and completion](emacs/hottm-pg-discovery.el), [Embark targets](emacs/hottm-pg-embark.el), [editor query](emacs/hottm_discovery.mlg), [plugin build](emacs/dune), [Dune launcher](emacs/hottm-pg-dune-top), [editor guide](emacs/README.md) | Proof General editing and completion. Only the editor launcher loads the read-only name, type and binding queries. Mathematical files do not import it. |

Source notices and licenses are listed in the [project license guide](../LICENSE.md). The [Rocq license text](LICENSE) accompanies the derived numeral code.
