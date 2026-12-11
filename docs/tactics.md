# Tactics before the foundation

Ordinary proofs receive the tactics from `From HoTTM Require Import Foundation.` The independent Ltac2 implementation can also run in a file that is still defining its mathematical prerequisites. The integration test queries the available eliminators on either side of the declaration of `eq_dom_rect`. After that declaration closes, the same query can also try the based principle. Each call reads the current environment. [Tactic source](../Infra/Tactics.v) · [Foundational proof](../Foundation/Equality.v)

In proofs of HoTTM identity, `refl.` checks the two endpoints using the tactic’s exact matching rule. `refl (f x).` elaborates the supplied point and checks `refl (f x)` against the goal by conversion. Write the constructor directly for a reflexive path in terms and patterns, including `exact (refl (refl a)).` Rocq’s native `reflexivity` retains its usual behavior. [Regression examples](../Tests/Integration/FoundationalInterfaces.v)

## Foundational reduction

`simpl` and `cbn` compute a fully applied identity or composition, path action on reflexivity, and transport of an element along reflexivity. The terms `id A` and `g ∘ f` elaborate directly to lambdas. Beta reduction suffices when either is applied. Concatenation computes when both path arguments reduce to constructors. With either path held variable, its name remains visible. For `Sig.lift_concat`, the analogous simplification requires constructors for both base paths and both fiber paths. Use the path unit laws or `simplify_concat` when reasoning about a symbolic path. [Checked examples](../Tests/Integration/FoundationalReduction.v)

For a fixed list of unfoldings, `cbv [ap eq_rect]` computes `ap (id A) (refl a)` to `refl a`. Here `eq_rect` is HoTTM’s two-endpoint eliminator. Using `cbv [ap]` exposes the call to `eq_rect`. The `cbn` whitelist retains its usual refolding behavior. [Equality definitions](../Foundation/Equality.v) · [Rocq reduction tactics](https://rocq-prover.org/doc/v9.1/refman/proofs/writing-proofs/equality.html)

## Choosing an elimination motive

For `p : a = b`, use `eq_rect` when both endpoints vary in the motive. Use `eq_dom_rect` when the motive fixes the source. Move hypotheses that belong to the motive back into the goal explicitly. For example, in `TypeSequence.lift_eq_to_center`, both boundary paths depend on endpoints and the witness `h` depends on both paths. Its proof begins as follows. [Sequential colimits](../Foundation/TypeSequence.v)

```coq
revert q r h.
elim p using eq_rect. intros x q r h.
```

`eq_elim?` previews applicable principles in the current context. `eq_elim` applies a unique applicable principle. The author decides which hypotheses to generalize. For a recursive datatype, inspect whether the argument needs a constructor case or a recursive hypothesis before choosing a scheme. [Equality elimination](equality-elimination.md) · [Proof guidelines](../AGENTS.md)

## Concatenation of equality paths

The following tactics are available through `HoTTM.Foundation.Equality`. They act on HoTTM path equalities at any dimension. They leave the residual equality as a goal, including when its two sides coincide.

| Command | Effect |
| --- | --- |
| `cancel_concat.` | Remove the maximal common prefix, then the maximal common suffix of the remaining factors. At least one side must contain a concatenation. An empty residual is the identity at the cut. |
| `cancel_concat in H.` | Derive the residual equality from `H` by right and left cancellation, then replace `H` in place. If the goal or a hypothesis depends on the proof `H`, use `pose proof H as K.` and cancel in `K`. |
| `simplify_concat.` | Simplify each side using the two unit laws and both orientations of inverse cancellation. It also reassociates surviving factors to the left. |
| `cancel_concat?.`, `cancel_concat? in H.`, `simplify_concat?.` | Display the common factors or reductions and the proposed equality. The query rolls back the entire inspection, including universe constraints. |

```coq
From HoTTM.Foundation Require Import Equality.

Example cancel_boundaries {A : Type} {a b c d : A}
  (p : a=b) (q r : b=c) (s : c=d) (h : q=r) :
  (p · (q · s))%_eq = (p · r · s)%_eq.
Proof. cancel_concat. exact h. Defined.

Example simplify_nested {A : Type} {a b c : A} (p : a=b) (q : b=c) :
  (p⁻¹ · (p · q))%_eq = q.
Proof. simplify_concat. exact (refl _). Defined.
```

The implementation reads the ordered factors of both concatenation trees. It compares factors by judgmental conversion with existing existential variables held fixed. Cancellation uses only contiguous factors at the two boundaries. Simplification can cancel the inverse of a whole block, expose another inverse pair after a reduction, and simplify the operand of an equality inverse. Local abbreviations can name a concatenation or an inverse. Other function applications are atomic. Each tactic fails with an explanation when it has no work. The diagnostic spelling reports that outcome successfully. [Rocq conversion](https://github.com/rocq-prover/rocq/blob/V9.1.1/theories/Ltac2/Unification.v) · [Worked proofs](../Tests/Integration/Concatenation.v)

## Elimination for graph realizations

Importing `HoTTM.Foundation.FreeEqGrpd` makes `elim g.` and `elim g using FreeEqGrpdRel_rect.` available for graph realizations in Ltac2. Both forms expose the object method and its dependent morphism obligation. Ordinary subjects keep Rocq’s standard elimination. [Mathematical interface](higher-inductives.md#graphs-and-their-realizations) · [Executable examples](../Tests/HIT/Elimination.v)

## Writing a tactic with a later dependency

Keep the absolute name as a list of Ltac2 identifiers. Resolve and instantiate it inside the function that runs on the goal. Here is a tactic that uses HoTTM’s actual `ap` as soon as its definition closes.

```coq
From HoTTM.Infra Require Import Tactics.

Ltac2 exact_ap f p :=
  let ap := TacticEnv.term (TacticEnv.equality @ap) in
  exact ($ap _ _ $f _ _ $p).
```

`TacticEnv.equality @ap` builds the name `HoTTM.Foundation.Equality.ap`. `TacticEnv.term` calls `Env.get` and `Env.instantiate`, and reports the full name on a miss. The term antiquotations splice values into an application that Rocq checks in the current goal. Supply the global’s implicit arguments explicitly when applying a spliced head. Instantiate separately for independent uses of a polymorphic rule. [Pinned Rocq 9.1.1 API](https://github.com/rocq-prover/rocq/blob/V9.1.1/theories/Ltac2/Env.v)

A literal `constr:(ap)`, a pattern containing `ap`, and `reference:(ap)` resolve the name when the tactic is defined. The same applies to a mathematical notation such as `(p · q)%_eq` that expands to a global. Rocq 9.1.1 rejects a term splice in a tactic pattern. To recognize a term, obtain its reference with `TacticEnv.require_ref` and inspect the application with `TacticEnv.application`. It compares canonical names of inductives, constructors and constants at the occurrence’s universe instance. This recognizes module aliases and `Include` without unfolding other definitions or adding universe constraints. Only the original head and arguments are returned. [Executable quotation and term tests](../Tests/Integration/TacticAvailability.v)

For optional rules, branch on `Env.get`. The equality selector records whether a scheme is missing, inapplicable, or applicable with a preview. It instantiates and tries each present scheme inside a backtracking boundary. The outer survey also rolls back type and sort inspection. Only the rule identity and its formatted obligations survive a successful trial. The applying command replays a unique choice with a fresh instance. [Selector and runnable commands](equality-elimination.md)

## Names observed in Rocq 9.1.1

| Declaration at the time of the call | Lookup |
| --- | --- |
| Imported global, or an earlier completed declaration in the file | `Env.get` accepts the full logical path in both cases. An unfinished proof is available as a theorem after it closes. |
| Two modules with the same basename | `Env.expand` enumerates suffix matches. `Env.path` identifies each result. The production lookup uses the exact path. |
| A definition inside an open section of a nested module | The path includes the library, modules, **and open section names**. Section variables are in context. After `End`, the section component disappears and generalized arguments become explicit product binders in the type. The two known forms of `SigmaIdentity.sig_eq` are tested on the actual source. |
| Section variable or section `Let` | A one-component name can name the section variable or local definition while the section is open. The section `Let` disappears on discharge. Use `Control.hyp` for proof hypotheses. |
| `Local Definition` or a sealed module | A local definition in an ordinary module remains accessible by its full path, including to a compiled consumer. Sealing a module with a signature hides fields omitted from that signature once the module closes. |
| Inductive with `#[private(matching)]` | Its type and constructor have global references. Rocq still enforces the restriction on case analysis outside the defining module. |
| Missing, undone, or as-yet undeclared name | `Env.get` returns `None`. The tactic reports the required name. The next invocation looks again. |

The logical file name matters during interactive development. For a raw REPL use the same `-Q` mapping as the compiler and `-topfile path/to/File.v`. A plain REPL uses `Top`. Dune supplies the file context for `dune rocq top Foundation/Equality.v`. [Batch and interactive regression](../Tests/Integration/check-tactic-availability.py)

## Migration inventory

Previously the core declared tactics beside the mathematics they quoted, and `Infra/Tactics.v` imported Equality. Now the independent `HoTTM.Infra` Dune theory requires only Ltac2. Equality imports the infrastructure, Homotopy and Equivalence extend Equality, and Logic and the Trocq bridge consume the core. The independent theory compiles the public source through its relative source link `Infra/Core/Tactics.v`. Use that path for `dune rocq top` when editing the tactic implementation. The mathematical modules include or export the relevant tactic groups so former qualified helpers and notation imports keep working. [Tactic theory](../Infra/Core/dune) · [HoTTM theory](../dune)

| Public tactics | Former location | Group in `Infra/Tactics.v` | Dependencies and behavior |
| --- | --- | --- | --- |
| `refl` / `refl0` | Equality | `EqualityTactics` | `refl.` recognizes HoTTM equality with matching endpoints. `refl a.` supplies its constructor at `a` and checks the goal by conversion. |
| `lhs`, `rhs`, `inverse` and their `…0` helpers | `Equality.EqNotations` | `EndpointTactics` | Equality, `Eq.concat` and `Eq.inv` were embedded by notation. The tactics keep the convertible `change` case, the `refine` split and the original goal order. The old notation module includes this group. |
| `cancel_concat` / `cancel_concat0`, `simplify_concat` / `simplify_concat0` | Equality | `EqualityTactics` | Construct proofs from the available path laws. Their query forms inspect the same factor sequences. |
| `construct` / `construct0` | Homotopy | `Construction` | Used only Rocq’s `unshelve econstructor`. It can run from the first import. |
| `pathelim` / `pathelim0`, `sig_eq_elim` | Equivalence | `EquivalenceTactics` | The first supplied `equiv_path_ind` to `elim`. The second quoted `eq`, `transport`, `Eq.inv` and `sig_eq` in a refinement. All are now runtime references. |
| `contradiction` / `contradiction0` | Logic | `LogicTactics` | Applied `initial_to` or supplied it a witness. Both forms use the same exact lookup. |
| `ua` in Ltac1 and Ltac2 | Trocq bridge | `UnivalenceTactic` | Both forms applied `Equivalence.ua`. They share one runtime implementation, also exported by the bridge. |
| `eq_elim?`, `eq_elim` | `Infra/Tactics.v` | `EqElim`, notations in `EqualityElimination` | `path` statically matched `Equality.eq`. The five scheme names were already dynamic. `rules` and `name` describe the candidates, `has_hole` and `unresolved` inspect the context, and `apply_rule` and `preview` perform elimination. `candidates`, `lines`, `report_only` and `select` serve the two commands. Lookup now precedes each trial. |

### Tactics with a narrower scope

| Location and names | Reason for retaining the implementation there |
| --- | --- |
| In the bridge, `hottm_path_graph`, `path_graph`, `trocq_path_with`, `transfer_under`, `trocq_goal_under` | The Elpi tactic reads Trocq’s companion database and dynamically locates the graph, inverse and univalence heads. The local Ltac wrappers build and check `Param44.Rel` witnesses using the bridge’s `id_to_param`, then invoke the installed translator. |
| In the bridge, `trocq_forward`, `with_explicit_graph`, `trocq_path_using`, `trocq_goal_using`, and the Ltac1/Ltac2 `trocq_path` and `trocq_relation` notations | The `in … as …` forms call the forward translator. The `using … [by …]` forms check `equiv_to_param_graph`, path orientation and the supplied compatibility proof before transfer. Their static Ltac1 and Elpi entry points and checked graph certificates belong to the opt-in bridge. [Bridge source](../Infra/Trocq/Bridge.v) |
| `trocq` with optional `to` and `with`, Ltac2 `transfer`, and `trocqoercion` in vendored `Param.v` and `TrocqLtac2.v` | These are the backend’s public translator, local argument adapters and coercion hook. They require its generated relation hierarchy, Elpi program and database. Declaration commands for predicates and univalence companions are vernacular plugins. [Backend architecture](trocq-architecture.md) |
| `expect_rules`, `same_hyp`, `check_query` in `Tests/Integration/EqualityElimination.v`, and the vendored Ltac2 test helper `by_label` | These assert selector results or exercise backend arguments within their own tests. The old `mynorm` and `myunfold` sketches in the tactic source are commented out. |

The migration started with exact lookup and the independent Ltac2 build, then moved construction and path tactics, then equivalence, logic and univalence tactics. The equality selector uses the same resolver. Run `nix develop --command make -j8 integration` for its proof-state snapshots, scoped-name tests and fresh compilation of the real `ap` scenario. Run `nix develop --command make -j8 all` for the live library and `nix develop --command make -j8 check-isolated` for the private Trocq build and kernel audits.
