# Mathematical dependencies and Rocq facilities

The foundation, arithmetic, topology, category theory and the Trocq backend use HoTTM types and equality.
The public transfer rules target HoTTM’s empty, unit, two-element, natural, list, optional,
sum and product types. Their vector indices and addition are native. A client can run
the same derivation on a Rocq datatype. The isolated registry test does so explicitly
for Rocq’s product, sum, list, option, booleans, naturals and empty proposition.

## Explicit external imports

Each entry provides an implementation facility. The table covers the maintained Rocq
sources, including integration tests and examples. The standard names in
`From Trocq Require Import Stdlib` denote Trocq’s local mathematical backend.

| File | External module | Use |
| --- | --- | --- |
| `Infra/Tactics/All.v` | `Ltac2.Ltac2` | Exports the proof language at the first stage of the foundation. |
| `Infra/Tactics/Concat.v` | `Ltac2.Ltac2`, `Ltac2.Printf`, `Ltac2.Unification` | Matches equality composites, tests unification and formats cancellation diagnostics. |
| `Infra/Tactics/TacticEnv.v` | `Ltac2.Ltac2`, `Ltac2.Printf` | Looks up current Rocq declarations, instantiates universes, and formats lookup errors. |
| `Infra/Tactics/cancel_concat.v` | `Ltac2.Ltac2`, `Ltac2.Printf` | Registers cancellation syntax and formats the residual equality. |
| `Infra/Tactics/construct.v` | `Ltac2.Ltac2` | Runs the constructor tactic and handles constructor goals. |
| `Infra/Tactics/contradiction.v` | `Ltac2.Ltac2` | Reads hypotheses and applies empty elimination. |
| `Infra/Tactics/elim.v` | `Ltac2.Ltac2` | Elaborates the motive and named elimination rule. |
| `Infra/Tactics/eq_elim.v` | `Ltac2.Ltac2`, `Ltac2.Printf` | Tries admissible equality eliminators and formats candidate diagnostics. |
| `Infra/Tactics/inverse.v` | `Ltac2.Ltac2` | Elaborates equality inversion against the current goal. |
| `Infra/Tactics/lhs.v` | `Ltac2.Ltac2` | Reads the left endpoint of an equality goal. |
| `Infra/Tactics/pathelim.v` | `Ltac2.Ltac2` | Implements the existing elimination syntax using the active Rocq goal. |
| `Infra/Tactics/refl.v` | `Ltac2.Ltac2` | Recognizes native equality goals and instantiates reflexivity. |
| `Infra/Tactics/rewrite.v` | `Ltac2.Ltac2`, `Ltac2.Printf` | Abstracts selected occurrences, elaborates transports and reports dependent-clause failures. |
| `Infra/Tactics/rhs.v` | `Ltac2.Ltac2` | Reads the right endpoint of an equality goal. |
| `Infra/Tactics/sig_eq_elim.v` | `Ltac2.Ltac2` | Elaborates elimination of equality in a dependent sum. |
| `Infra/Tactics/simplify_concat.v` | `Ltac2.Ltac2`, `Ltac2.Printf` | Normalizes a composite and displays its reduction steps. |
| `Infra/Tactics/ua.v` | `Ltac2.Ltac2` | Elaborates an equivalence against a goal of type equality. |
| `Infra/TrocqBridge.v` | `Ltac2.Printf` | Formats diagnostics for equality and relational transfer. |
| `vendor/trocq/generic/Database.v` | `elpi.elpi` | Declares the shared Elpi database, its grammar and persistent clauses. |
| `vendor/trocq/generic/inductives/Rm.v` | `elpi.apps.derive.param2` | Registers the derivation from a binary relation witness to equality of the images. |
| `vendor/trocq/generic/inductives/injection_lemmas.v` | `elpi.apps.derive.projK` | Reads constructor projectors and generates their injection lemmas. |
| `vendor/trocq/generic/inductives/mR.v` | `elpi.apps.derive.param2` | Uses the binary constructors registered with param2 to reconstruct a witness from an equality. |
| `vendor/trocq/generic/inductives/mymap.v` | `elpi.apps.derive` | Attaches the datatype-map derivation to Elpi’s derivation dispatcher. |
| `vendor/trocq/generic/inductives/sym.v` | `elpi.apps.derive.param2` | Uses the binary-translation database and registers the symmetry derivation. |
| `vendor/trocq/tests/inductives/registered_product.v` | `elpi.apps.derive.param2` | Tests the unmodified Elpi registration API in an independent process. |

The independent tactic units can compile before the mathematical declarations on
which they operate. They use Ltac2 to read Rocq’s live environment and construct
proof terms. `Printf` provides formatted diagnostics; `Unification` tests whether
two terms unify without committing the trial assignments. Elpi and its derivation
programs supply metaprogramming, registration and constructor projection. Constructor
discrimination in a generated Trocq proof applies HoTTM’s equality action to a
classifier with values in `Two`, then eliminates the impossible equality
`Two.one = Two.zero`.

Two test drivers also generate small Rocq inputs. The equality-eliminator test loads
`Ltac2.Printf` to capture diagnostics. The backend handoff test adds `elpi.elpi`
to an isolated input to check that a dependency change invalidates the cached build.

## Loaded libraries and kernel terms

HoTTM compiles its cumulative foundation with `-noinit`. A stock Rocq session loads
16 prelude libraries in the pinned toolchain. A fresh `rocq repl -noinit`
starts with no loaded libraries. Ltac2 and Rocq-Elpi themselves load Rocq implementation
libraries, even when the caller uses `-noinit`. The Trocq test suite also invokes
the ordinary Rocq toplevel to exercise interoperability. Importing a tactic can load
a library without placing any of its constants in a mathematical statement or proof.

`make check-kernel` rechecks the compiled libraries and inspects their kernel
references, including opaque proofs, constructors, case analyses and projections.
It checks every intermediate declaration and recompiles the eleven maintained Trocq
examples with `-noinit`. The audit identifies Elpi’s
`param_db` and `store_param` entries separately and rejects a mathematical proof
depending on that metadata. Two interoperability controls deliberately give native
Rocq tactics a Rocq equality. The isolated suite inspects the same kernel references
in every unit test in the vendored test manifest. Its registry tests also check both
directions of dispatch and all 36 classes on each of the two option types.
[Kernel audit](../Tests/Integration/mathematical_dependencies.py) ·
[Native registration](../Tests/Trocq/NativeBackend.v) ·
[Stock inputs](../vendor/trocq/tests/inductives/polymorphic.v)

Rocq’s numeral plugin reads decimal and hexadecimal strings through HoTTM’s
registered digit constructors. Both unary and binary natural syntax use total
unsigned readers. The bridge’s partial readers of signed inputs into naturals return HoTTM’s `option`.
The [signed integers](../Mathematics/Arithmetic/Integers.v) use the unsigned folds
for both signs. The [polynomial printer](../Mathematics/Arithmetic/Polynomials.v)
uses the bridge’s `option` to decline a numeral for a nonconstant polynomial.
The parsing protocol requires no mathematical import. The four original Mathematical
Components examples are retained outside the ordinary build and pinned development
shell. [Numeral declarations](../Infra/RocqNumberBridge.v) ·
[Arithmetic client](../Foundation/NaturalNumber.v) · [Native examples](../Tests/Integration/ModularTransfer.v)
