# Tactics before the foundation

Ordinary proofs receive the tactics from `From HoTTM Require Import Foundation.` The independent Ltac2 implementation can also run in a file that is still defining its mathematical prerequisites. The integration test queries the available eliminators on either side of the declaration of `eq_dom_rect`. After that declaration closes, the same query can also try the based principle. Each call reads the current environment. [Tactic source](../Infra/Tactics/All.v) · [Foundational proof](../Foundation/Equality.v)

In proofs of HoTTM identity, `refl.` checks the two endpoints using the tactic’s exact matching rule. `refl (f x).` elaborates the supplied point and checks `refl (f x)` against the goal by conversion. Write the constructor directly for a reflexive path in terms and patterns, including `exact (refl (refl a)).` Rocq’s native `reflexivity` retains its usual behavior. [Regression examples](../Tests/Integration/FoundationalInterfaces.v)

On a goal `A ≃ B`, `equiv_from_qinv.` applies `quasi_invertible_map_to_equiv` and leaves the goal `QuasiInvertibleMap A B`. Supply the forward map, inverse, unit, and counit in that order. [Equivalence](../Foundation/Equivalence.v)

## Rewriting synthetic equalities

For `p : a = b`, use `rewrite p.` in the goal or `rewrite p in H.` in a hypothesis. Use `<-` for the inverse direction. For example, `rewrite p at 2.` selects the second occurrence and `rewrite p, q.` makes two successive substitutions. A conditional lemma can leave proof obligations, or discharge them with `by`. The notation uses Rocq’s occurrence abstraction and lemma instantiation. Its mathematical rules are HoTTM’s based equality eliminators. When the path is later specialized to reflexivity, the resulting transport computes even in an arbitrary family. [Implementation](../Infra/Tactics/rewrite.v) · [Examples](../Tests/Integration/SyntheticRewrite.v)

A hypothesis can occur in the types of later hypotheses and in the goal. Rewriting it reindexes those dependent uses together. An explicit partial selection must form a well-typed motive. The tactic reports an incompatible selection. For a type identification `ua e`, rewriting a value can compute by the maps of `e`. On an endomorphism it computes by conjugation. Other families admit substitution by equality elimination. A split surjection or a relation between independently supplied operations can support transfer without identifying the carriers. Use `trocq_relation` or a registered Trocq translation in those cases. [Mathematical bridge](../Infra/TrocqBridge.v) · [Transfer guide](trocq-tutorial.md)

Rewriting a local definition acts on its type. A value-only clause such as `in (value of H)` is unsupported for synthetic equality. Under a binder, explicitly instantiating the lemma can resolve a match that depends on the bound variable. When inference gives the wrong universe to a dependent motive, state the family in `transport`. The proof of `fermat_little_nondivisible` records one such case. [Fermat’s little theorem](../FermatLittleTheorem.v)

### Rewriting along a loop

For `p : a = a` and `x : P a`, `rewrite p in x.` transports the element around the loop. Its type still displays as `P a`. In a goal, `rewrite p.` takes a solution back along the loop. The prefix `<-` reverses each direction.

```coq
From HoTTM.Mathematics Require Import UnivalentFamilies.

Definition swap := equiv_involution (A := Two) two_swap two_swap_involution.
Definition flip (x : Two) : Two.
Proof. rewrite (ua swap) in x. exact x. Defined.
Example flip_zero : flip Two.zero = Two.one := refl _.
Example flip_agrees x : transport (λ X : Type ↦ X) (ua swap) x = flip x :=
  transport_ua swap x.
```

The selected map computes judgmentally on `Two.zero`. Its agreement with ordinary transport uses the counit of univalence. For `e : A ≃ A` and `f : A → A`, `rewrite (ua e) in f at 1.` precomposes with the inverse of `e`. Selecting `at 2` postcomposes with `e`. To expose a particular family before selecting occurrences, use `change (P a) in x.` or `change (P a).` in the goal.

An explicit rewrite rejects a loop that reduces to `refl`. Unbounded `rewrite !p.` and `rewrite ?p.` apply a matching loop once, even if reindexing changes later hypotheses. Further automatic steps require nonconvertible endpoints. Use `rewrite 2!p.` to request two actions. Avoid wrapping a loop rewrite in Ltac2’s general `repeat`. Its proof-state progress check can discard a substitution that leaves the goal unchanged or keep reindexing dependent hypotheses indefinitely. [Checked loop actions](../Tests/Integration/SyntheticRewrite.v)

## Foundational reduction

`simpl` and `cbn` compute a fully applied identity or composition, path action on reflexivity, and transport of an element along reflexivity. The terms `id A` and `g ∘ f` elaborate directly to lambdas. Beta reduction suffices when either is applied. Concatenation computes when both path arguments reduce to constructors. With either path held variable, its name remains visible. For `Sig.lift_concat`, the analogous simplification requires constructors for both base paths and both fiber paths. Use the path unit laws or `simplify_concat` when reasoning about a symbolic path. [Checked examples](../Tests/Integration/FoundationalReduction.v)

For a fixed list of unfoldings, `cbv [ap eq_rect]` computes `ap (id A) (refl a)` to `refl a`. Here `eq_rect` is HoTTM’s two-endpoint eliminator. Using `cbv [ap]` exposes the call to `eq_rect`. The `cbn` whitelist retains its usual refolding behavior. [Equality definitions](../Foundation/Equality.v) · [Rocq reduction tactics](https://rocq-prover.org/doc/v9.1/refman/proofs/writing-proofs/equality.html)

## Choosing an elimination motive

For `p : a = b`, use `eq_rect` when both endpoints vary in the motive. Use `eq_dom_rect` when the motive fixes the source. Move hypotheses that belong to the motive back into the goal explicitly. For example, in `TypeSequence.lift_eq_to_center`, both boundary paths depend on endpoints and the witness `h` depends on both paths. Its proof begins as follows. [Sequential colimits](../Foundation/TypeSequence.v)

```coq
revert q r h.
elim p using eq_rect. intros x q r h.
```

`eq_elim?` previews applicable principles in the current context. `eq_elim` applies a unique applicable principle. The author decides which hypotheses to generalize. For a recursive datatype, inspect whether the argument needs a constructor case or a recursive hypothesis before choosing a scheme. [Equality elimination](equality-elimination.md) · [Choosing eliminators](primitive-elimination.md)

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

## Elimination for quiver realizations

Importing `HoTTM.Foundation.FreeEqualityGroupoid` makes `elim g.` and `elim g using FreeEqualityGroupoidRel_rect.` available for quiver realizations in Ltac2. Both forms expose the object method and its dependent morphism obligation. Ordinary subjects keep Rocq’s standard elimination. [Mathematical interface](higher-inductives.md#quivers-and-their-realizations) · [Executable examples](../Tests/HIT/Elimination.v)

## Writing a tactic with a later dependency

Keep the absolute name as a list of Ltac2 identifiers. Resolve and instantiate it inside the function that runs on the goal. Here is a tactic that uses HoTTM’s actual `ap` as soon as its definition closes.

```coq
From HoTTM.Infra.Tactics Require Import All.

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
| A definition inside an open section of a nested module | The path includes the library, modules, **and open section names**. Section variables are in context. After `End`, the section component disappears and generalized arguments become explicit product binders in the type. The two known forms of `SigmaIdentity.sigma_eq_type` are tested on the actual source. |
| Section variable or section `Let` | A one-component name can name the section variable or local definition while the section is open. The section `Let` disappears on discharge. Use `Control.hyp` for proof hypotheses. |
| `Local Definition` or a sealed module | A local definition in an ordinary module remains accessible by its full path, including to a compiled consumer. Sealing a module with a signature hides fields omitted from that signature once the module closes. |
| Inductive with `#[private(matching)]` | Its type and constructor have global references. Rocq still enforces the restriction on case analysis outside the defining module. |
| Missing, undone, or as-yet undeclared name | `Env.get` returns `None`. The tactic reports the required name. The next invocation looks again. |

The logical file name matters during interactive development. For a raw REPL use the same `-Q` mapping as the compiler and `-topfile path/to/File.v`. A plain REPL uses `Top`. Dune supplies the file context for `dune rocq top Foundation/Equality.v`. [Batch and interactive regression](../Tests/Integration/check-tactic-availability.py)

## Tactic sources

The independent [tactic theory](../Infra/Tactics/dune) builds against Ltac2. Each tactic is defined in the file of the same name. [All.v](../Infra/Tactics/All.v) exports the elementary tactics used from the start of the foundation.

| Tactics | Sources |
| --- | --- |
| Reflexivity, choice of an intermediate endpoint, inversion | [refl](../Infra/Tactics/refl.v), [lhs](../Infra/Tactics/lhs.v), [rhs](../Infra/Tactics/rhs.v), [inverse](../Infra/Tactics/inverse.v) |
| Cancellation and simplification, including previews | [cancel_concat](../Infra/Tactics/cancel_concat.v), [simplify_concat](../Infra/Tactics/simplify_concat.v) |
| Construction and empty elimination | [construct](../Infra/Tactics/construct.v), [contradiction](../Infra/Tactics/contradiction.v) |
| Equivalence induction, equality of dependent pairs, univalence | [pathelim](../Infra/Tactics/pathelim.v), [sig_eq_elim](../Infra/Tactics/sig_eq_elim.v), [ua](../Infra/Tactics/ua.v) |
| Substitution along synthetic equality | [rewrite](../Infra/Tactics/rewrite.v) |
| Equality elimination and its preview | [eq_elim](../Infra/Tactics/eq_elim.v) |
| Free equality groupoid elimination, available from `FreeEqualityGroupoid.v` | [elim](../Infra/Tactics/elim.v) |

[TacticEnv.v](../Infra/Tactics/TacticEnv.v) resolves the declarations in the current proof. [Concat.v](../Infra/Tactics/Concat.v) supplies the two word tactics with their common operations on composites.

### Trocq and the proof language

An explicit motive can carry useful universe information. In the experimental arithmetic, `fermat_little_nondivisible` substitutes the prime totient formula into a congruence. With the small natural-number instance inferred at this declaration, bare `rewrite <- totient_prime` is rejected by Rocq’s universe checker. The proof supplies the exponent family to `transport`. The integer polynomial normalizers and the residue and open-set examples use ordinary rewriting. [Fermat](../FermatLittleTheorem.v) · [Integer factorization](../FundamentalTheoremOfArithmetic.v) · [Homeomorphisms](../Mathematics/Topology/Homeomorphisms.v)

Maintained proof scripts use Ltac2, including the vendored mathematical backend. The bridge checks companion equivalences, orientation and explicit certificates before calling the translator. Rocq-Elpi exposes its tactic grammar through Ltac1, so five small quotations marshal names or terms into Elpi. Goal selection, proof construction and validation are in Ltac2 or Elpi. The four original Mathematical Components examples retain their upstream proof language. [Bridge](../Infra/TrocqBridge.v) · [Elpi argument adapters](../vendor/trocq/generic/TrocqLtac2.v) · [Native arithmetic applications](../Tests/Integration/ModularTransfer.v)
