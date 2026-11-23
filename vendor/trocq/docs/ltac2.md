# Using Trocq from Ltac2

Import `TrocqLtac2` alongside the usual Trocq interface. In an Ltac2 proof
the spelling is the same as in Ltac1.

```coq
From Ltac2 Require Import Ltac2.
From Trocq Require Import Trocq TrocqLtac2.

Section Example.
  Context (A B : Type) (back : B -> A).
  Local Definition via_B := mkParam01 back.
  Trocq RelatedWith via_B via_B.

  Definition transfer_B (b : B) : A.
  Proof. trocq to B with via_B. exact b. Defined.
End Example.
```

## Tactic forms

| Existing syntax and example | Arguments | Ltac1 implementation | Ltac2 support |
| --- | --- | --- | --- |
| `trocq` | Infer the target using the default translations | Calls `elpi trocq` without arguments | Same syntax |
| `trocq to B` | A Rocq term specifying the new goal | Passes `"to"` and an elaborated `constr` | Same syntax, including compound terms and `$target` |
| `trocq with R S` | Zero or more space-separated label identifiers, in order | Passes `"with"` and an `ident_list` as individual strings | Same syntax, including `with` alone and `$label` |
| `trocq to B with R S` | Target followed by labels | Passes both argument groups to Elpi in that order | Same syntax |

`Param` declares and exports the Elpi tactic and defines the four Ltac1
notations. The ordinary `Trocq` module re-exports `Param` and `Vernac`.
Elpi's `parse-goal` recognizes the four argument shapes. Its `solve` loads
the requested translations and refines the goal with `comap`, leaving the
translated goal to prove. [Ltac1 declarations](../std/Param.v#L44) ·
[Public exports](../generic/Trocq.v#L14) · [Elpi parser and transfer](../elpi/tactic.elpi#L41)

The target can refer to terms in the proof context. Each label names a
reference under which translations were registered with `Trocq RelatedWith`.
Elpi resolves the name at invocation time. An empty list uses the default
translations. The grammar has no hypothesis selector, occurrence clause or
tactic-valued argument. [Argument resolution](../elpi/util-rocq.elpi#L81) ·
[Label registration](../elpi/vernac.elpi#L99)

The low-level Ltac1 call, for example `elpi trocq "to" (B) "with" (R)`,
also accepts Elpi arguments directly. It uses the same parser. The other
declared Elpi tactic, `trocqoercion`, is a coercion fallback that the
elaborator calls with a value and its type. Capitalized commands such as
`Trocq Use`, `Trocq RelatedWith` and `Trocq Coercion On` remain vernacular
in either proof mode. [Coercion hook](../std/Param.v#L55) ·
[Fallback arguments](../elpi/coercion.elpi#L51) · [Vernacular entry point](../generic/Vernac.v#L19)

## Writing Ltac2 tactics

Use the notation for literal clauses, or pass an optional target and a list
of identifiers to `TrocqLtac2.transfer : constr option -> ident list -> unit`.
For example, both of these tactics transfer to the type of a local hypothesis.

```coq
Ltac2 via_one hyp label :=
  let target := Constr.type (Control.hyp hyp) in
  trocq to $target with $label.

Ltac2 via_many hyp labels :=
  TrocqLtac2.transfer (Some (Constr.type (Control.hyp hyp))) labels.
```

In the example above, `via_one @b @via_B` and `via_many @b [@via_B]` can
each replace the transfer step. Use `None` to infer the target and `[]` to
use the default registrations.

## Implementation and extension

One notation parses the two optional clauses and elaborates the target in
each focused goal. A function-only interface would require callers to build
options and lists even for literal arguments. Quoting the four Ltac1
notations individually would duplicate the grammar, and Ltac1's
`ident_list` rejects a computed list in a single identifier slot. The
function uses the same Ltac1-to-Elpi argument conversions as `Param`.
Two quotations cover an inferred or supplied target, each carrying the
entire label list. Rocq-Elpi 3.4.0 exposes the tactic through Ltac1.
[Ltac2 implementation](../generic/TrocqLtac2.v) · [Rocq Ltac2 notation and interoperability](https://rocq-prover.org/doc/V9.1.0/refman/proof-engine/ltac2.html)

The module imports only Ltac2 and Trocq's tactic provider, `Param`.
Importing `TrocqLtac2` adds the notation without selecting a proof mode.
If Trocq gains a new tactic clause, update the notation and argument
conversion together and add a proof comparison for it.
[Regression proofs](../tests/unit_ltac2.v)
