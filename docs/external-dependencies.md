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

The independent tactic units can compile before the mathematical declarations on
which they operate. They use Ltac2 to read Rocq’s live environment and construct
proof terms. `Printf` provides formatted diagnostics; `Unification` tests whether
two terms unify without committing the trial assignments. The native OCaml plugins generate the checked registration and constructor code.
The [optional historical comparison](native-trocq.md) retains its own Rocq-Elpi installation and tests.

## Native isolation check

The [source-only build](native-trocq.md) uses Rocq 9.1.1 and Zarith on the OCaml search path.
The seven HoTTM plugins link to the Rocq runtime and one another.
The [source generator](../tools/native-transfer.py) uses the [HoTTM transfer sources](../Infra/Transfer/README.md).
The [stock datatype client](../Tests/Trocq/check-native-interop.py) loads Corelib only in a separate process.

## Loaded libraries and kernel terms

The compiler and dependency scanner both use `-boot` with explicit logical paths.
Dune disables its implicit standard library mapping. [Two source changes](../tools/native-ltac2.py)
replace the stock Ltac2 dependency on `Corelib.Init.Ltac` in private copies of the pinned sources.
The installed library is untouched. The failing `easy` placeholder keeps `now` unavailable.
The [bootstrap test](../Tests/Trocq/check-bootstrap.py) verifies the expected failures, Ltac1
interoperation, the default proof mode, synthetic equality and negative imports.

`make check-kernel` rechecks the compiled libraries, all 38 Ltac2 libraries, the 27 transfer
modules and the eleven [transfer examples](../Tests/Trocq/Examples). The examples take
their mathematical inputs as section variables. The [kernel check](../Tests/Integration/kernel_context.py)
requires exactly the four univalence principles, the two free equality groupoid
principles and `Logic.lem` across the entire inventory. It also checks the references
of all mathematical declarations including opaque proofs, constructors, case analyses and
projections. The [rewrite controls](../Tests/Integration/SyntheticRewrite.v) register their own
test equality for Rocq’s tactics in a separate client.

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
