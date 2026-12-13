# Equality elimination

Import `HoTTM.Infra.Tactics.All` in an Ltac2 proof. For a local path `p`,
`eq_elim? p.` prints each applicable declaration, the fixed and abstracted
endpoints, an explicit command, and the resulting base goal. `eq_elim p.`
applies a unique choice. With several choices it fails and displays the
alternatives. With none it fails with a diagnostic.

The carrier of `eq_dom_rect` is non-maximally implicit. A fixed-initial-endpoint motive accepts `elim p using eq_dom_rect.` directly, and ordinary terms still use `eq_dom_rect x P b y p`. The right-endpoint principle `eq_cod_based_rect` in `HoTTM.Foundation.Equality` follows the same convention. [Rocq implicit arguments](https://rocq-prover.org/doc/V9.1.1/refman/language/extensions/implicit-arguments.html) · [Checked term and tactic applications](../Tests/Integration/Concatenation.v)

The tactic module can be imported before Equality. The commands are also
exported by Equality itself. Before `eq_dom_rect` is declared, `eq_elim`
can already use `eq_rect` on a suitable two-endpoint motive. A query lists
missing rules by full name. If every available rule fails, it names the
rules it tried. The same commands see a new principle as soon as its proof closes.

Both `eq_dom_rect@{i m}` and `eq_cod_rect@{i m}` generalize the family and base method and use a primitive case on the path. The levels are independent. The earlier spelling `eq_cod_based_rect@{i m}` is a transparent alias. Old three-slot calls to either based rule can drop the last level. The separate `typefamily_on_eqs_unbased_to_based@{i m}` applies its supplied eliminator to a constant family at reflexivity. The unbased spelling `eq_unbased_rect` elaborates to `eq_rect`. [Motive, universe and computation examples](primitive-elimination.md)

The generated Set eliminator uses `eq_rect@{i Set}`. Its public instance
is `eq_rec@{i}`. Existing calls that explicitly supplied a second universe
can drop it. The `eq_rect@{i m}` motive still ranges over arbitrary levels.

Function extensionality uses a common function-space level and a higher level for its univalence witness. These instances occur in the foundation.

| Declaration | Universe instance | Constraints |
| --- | --- | --- |
| `idtoequiv` | `@{i h}` | i < h |
| `Fiber.equiv_path` | `@{i j k}` | i, j ≤ k |
| `funext_weak` | `@{i j k c h t}` | i, j ≤ k ≤ c, c < h and k < t |
| `funext_equiv`, `funext`, `happly_funext`, `funext_happly` | `@{i j k h}` | i, j ≤ k and k < h |

```coq
From HoTTM.Infra.Tactics Require Import All.
From HoTTM.Foundation Require Import Equality.

Example fixed_base {A : Type} (x y : A) (p : x = y)
  (P : ∏ z : A, x = z → Type) (b : P x (refl x)) : P y p.
Proof.
  eq_elim? p.  (* eq_dom_rect fixes x and abstracts y and p. *)
  eq_elim p.   (* The remaining goal is P x (refl x). *)
  exact b.
Defined.

Example two_choices {A : Type} (x y : A) (p : x = y) : ap (id A) p = p.
Proof.
  eq_elim? p.
  elim p using @HoTTM.Foundation.Equality.eq_rect.
  intro z. exact (refl (refl z)).
Defined.
```

In the second example, `eq_rect` asks for the reflexive case at every
`z : A`. The other displayed command uses `eq_dom_rect` and asks for
that case at the original `x`. Both commands leave the base case to the user.

## What makes a rule applicable

The selector recognizes hypotheses whose type reduces at the head to
`HoTTM.Foundation.Equality.eq`. It runs Rocq’s `elim p using …` with a fresh
universe instance of each candidate. Rocq constructs the dependent motive
from the conclusion while other hypotheses keep their declared types.
A witness `w : P y p` can therefore block abstraction in a goal that uses
`w` at those indices. The user can `revert w.` and ask again. An unused
witness can stay in the context.

A trial must expose exactly one reflexivity case, counting any goals newly
placed on the shelf. Holes reachable from the path or the conclusion,
including through local definitions, must already be resolved. Each trial
rolls back, including successful ones. Only its formatted preview survives.
The query also rolls back the initial type inspection. A unique choice is
replayed on the original goal.

| Declaration in `HoTTM.Foundation.Equality` | Fixed endpoint | Abstracted | When tested |
| --- | --- | --- | --- |
| `eq_rect` | None | `x, y, p` | Every native path |
| `eq_dom_rect` | Initial `x` | `y, p` | Every native path |
| `eq_rec` | None | `x, y, p` | Goal has sort `Set` or `Prop` |
| `eq_ind` | None | `x, y, p` | Goal has sort `Prop` |
| `eq_sind` | None | `x, y, p` | Goal has sort `SProp` |

The small-sort check prevents a trial from specializing a flexible `Type`
universe to `Set`. The command accepts a local identifier. Equivalence
induction (`pathelim`) and construction of Sigma equalities (`sig_eq_elim`)
have separate interfaces.

## Extending the collection

For another native path eliminator with one reflexivity case, add its
declaration name to `EqElim.rules` in `Infra/Tactics/eq_elim.v`. Use `Both` or
`FixedInitial` to describe its motive. A different endpoint arrangement or
number of premises also needs matching display and obligation checks.
The tactic resolves these public signatures at each invocation. Rocq
supplies fresh universe instances and checks the applications. The
authoring guide covers qualified names, open sections and rollback.
[Writing tactics](tactics.md)

Run `nix develop --command make -j8 integration` to exercise the commands.
The regressions replay `ap_id`, the based-path contraction, and the projection
lemma used by `happly_funext`. [Regression proofs](../Tests/Integration/EqualityElimination.v)
