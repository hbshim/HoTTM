# HoTTM

Use `eq_elim? p.` to inspect the available path induction rules and their base cases.
[Equality elimination tactics](docs/equality-elimination.md)

For the choice of motive, universe levels and open computation, see the [guide to primitive case analysis and named elimination](docs/primitive-elimination.md).

Import `HoTTM.Infra.Tactics` before starting a mathematical development.
Tactics look up each required declaration in the current proof environment.
[Writing tactics and migration inventory](docs/tactics.md)

## Foundation

Each file in `Foundation/` exports its immediate predecessor. Import the stage whose mathematics you need, or import `HoTTM.Foundation.HigherInductives` for the whole development and the HIT commands. [Foundation order and imports](docs/HoTTM-manual.md#foundational-order)

The mathematical library extends the foundation with equality algebra, descent, truncation levels, smallness and classifiers. Import the module for the construction you need. [Mathematical library and source credits](docs/native-mathematics.md)

## Foundation syntax

A dependent product is `∏ x : A, B x` and a dependent sum is `∑ x : A, B x`. The binder `∃ x : A, B x` also carries a witness. Its projections `w.1` and `w.2` recover the witness and its evidence. Use `exists_merely` for the propositionally truncated construction. [Basic types](Foundation/BasicTypes.v) · [Truncated existence](Foundation/RelationalComposition.v)

In function scope, `id A` and `g ∘ f` elaborate to lambdas. In type scope, `0`, `1` and `2` denote the empty, unit and two-element types. The point of `1` is `One.pt`, and the two elements of `2` are `0_2` and `1_2`. Natural literals use `%nat`. The type formers `A + B` and `A × B` use `%type`. Natural comparison with a specified difference uses `(n ≤ m)%nat`, and comparison by a strict inequality or equality uses `(n ≤ m)%nat_compare`. [Notation declarations](Foundation/Notations.v) · [Natural numbers](Foundation/NaturalNumber.v)

For `p : x = y` and `u : P x`, `transport P p u : P y`. The path `Eq.unit p` goes from `(refl x · p)%_eq` to `p`, and `Eq.counit p` goes from `p` to `(p · refl y)%_eq`. Both concatenands must reduce to reflexivity for constructor computation. Use `p⁻¹%_eq` for path inversion, `H⁻¹%_hmtp` for pointwise homotopy inversion and `e⁻¹%_equiv` for the inverse equivalence. [Equality](Foundation/Equality.v) · [Checked examples](Tests/Integration/FoundationalInterfaces.v)

## Building HoTTM with Trocq

After the sources have synchronized, run `nix develop --command make -j8 all` at the repository root and open the proof in Proof General. Each machine builds into its local cache and reuses it when you return. Make and the flake select the same directory automatically. The flake supplies the native compiler, binary tools and platform SDK. [Build locations and verified platforms](docs/build-portability.md)

Run the isolated regression suite from the repository root.

```sh
nix develop --command make -j8 check-isolated
```

`make check` is an alias for `make check-isolated` inside the pinned shell.
Each run builds the five stable modules from `Foundation/` as
`HoTTM.Foundation`. It compiles the working sources of the vendored backend,
its upstream tests, the bridge and the HoTTM fixtures in a fresh directory with
a private Trocq installation and Rocq declaration plugin. All of them use the same compiled native equality
and equivalence. The suite owns the De Morgan equivalence and the conversion
between unary naturals and a low-bit representation. Refresh these fixtures
explicitly during test maintenance. [De Morgan](Tests/Trocq/Frozen/DeMorgan.v) · [Low-bit conversion](Tests/Trocq/Frozen/LowBit.v)

`Univalence Theorem` and `Univalence Definition` publish a computational
`_equiv` companion at `Defined.`. For an existing transparent equality, use
`Trocq Derive Equiv name.` in its module. The isolated suite checks both
transfer directions by reflexivity, including contravariant domains, and
exercises undo and recompilation. [Working syntax](docs/trocq-tutorial.md#1-transfer-one-value)

The isolated workspace contains no other mathematical files from `Foundation/`,
`Infra/` or the repository root. In particular, the build and its dependency
scan can run while `Foundation/Logic.v` or `Foundation/NaturalNumber.v` has
open proofs. The suite runs upstream `test-std`, the path and registration
tests, 54 function cases, 36 universe cases and 36 inductive classes for each
of ten datatypes. Each run prints its report directory under the local cache's `_build-trocq/`.
It holds the fixture dependency graph, proof and assumption logs, and kernel
universe reports. A failed run also retains its build workspace. [Isolated build inputs](Tests/Trocq/check-isolated.sh)

For the live development, run these targets inside `nix develop`.

| Command | Scope |
| --- | --- |
| `make -j8 all` | Build the complete current mathematical development. |
| `make -j8 foundations` | Build the complete cumulative foundation through `HigherInductives`. |
| `make -j8 integration` | Check cumulative imports, the public interfaces, computation rules, tactics and HIT commands. [Interfaces](docs/mathematical-structures.md) |
| `make -j8 trocq` | Build the stable core and install the editable backend into `$TROCQ_PREFIX/Trocq` in the local cache. |

The live targets use `$DUNE_BUILD_DIR` in the local cache. Plain `make` builds `all`. The
production bridge is `HoTTM.Infra.Trocq.Bridge`.
The shell supplies the pinned Rocq 9.1 and Rocq-Elpi 3.4.0 toolchain.
[Tutorial](docs/trocq-tutorial.md) · [Developer reference](docs/trocq-architecture.md)

## Reading the universe audit

Each matrix reimports its compiled proof objects. A test-only Rocq command
reads the kernel's abstract universe context, visits every constraint, and
inspects universe occurrences in types, constructor signatures and transparent
bodies. Each run writes `*-contexts.tsv` in its report directory. The matching
`*-constraints.tsv.gz` files give both endpoints and the comparison for every
edge. From that directory, this command selects the branching tree on the pinned toolchain.

```sh
gzip -dc PolymorphicInductives-constraints.tsv.gz | awk '$1 == "Tree_rel44"'
```

A label such as `v0` indexes a generalized parameter of that declaration.
A fully qualified level names a fixed universe. The audit records `Set`
separately. The regular strong rules have only constraints between generalized
levels. The high-universe tests explicitly put Corelib's monomorphic
`Logic_lemmas.equality.u0` below their lowest parameter. The two automatic
template examples also place the source template default below that parameter.
The negative controls include an upper bound visible only in a constraint
and a named sort occurring in a proof body. Assumptions are checked separately.

## Deriving polymorphic inductive relations

Import `Trocq.Relnm` and request the full hierarchy for a universe-polymorphic
inductive. This derives the binary relation and its constructors, then all
36 classes through `rel44`. A missing prerequisite makes the command fail.

```coq
From Trocq Require Import Relnm.
Set Universe Polymorphism.
Inductive Tree@{u} (A : Type@{u}) : Type@{u} :=
| leaf (x : A)
| branch (l r : Tree A).
#[only(trocq_poly)] Elpi derive Tree.
Check Tree_rel44.
```

The same command handles regular template inductives with uniform type
parameters, including recursive constructors. It asks Rocq for the parameter
sorts of an application with holes and for constructor types at those
parameters. The stock binary translator then works in that context, and
Trocq registers the checked relation and constructors. The regression uses
a fresh recursive `RawTemplate` with no existing registration. For a
two-parameter template, the checked `TemplatePair_R@{i j k}` has exactly
`i <= k` and `j <= k`. Its two carrier sorts can be chosen independently. The relation sort must accommodate both. A separate
direct stock derivation, `StockTemplate_R`, reproduces the copied default.

The fully general command rejects a carrier that stays explicitly bounded
after elaboration. The `Mixed` regression checks that Rocq accepts its first
argument above its template default and rejects a second argument above the
declared bound. Indexed templates, records and nonuniform parameters are
outside the new automatic adapter. Existing registrations remain available.
The standard product, list, option and sum register their binary relations
and constructors directly, as illustrated in `vendor/trocq/generic/Param_prod.v`.
The closed datatypes `nat`, `bool` and `False` derive their strong rules with
the same polymorphic entry point as the open datatypes.

The minimal stock reproducer is `vendor/trocq/tests/inductives/derive_registered_product.v`.
The registry probe runs without importing Trocq. On 3.4.0 it expects
the original `global` diagnostic for both the type and its constructor, and
when deriving a wrapper containing a product. On 3.5.1 the same inputs pass.
The Trocq tests run on both versions and check the two actual universe
instances in each compiled example. The branching-tree test also uses
`trocq to` and checks that the resulting proof refers to `Tree_rel44`.
On the 3.4.0 pin, `Tree_rel44` has 5,786 generalized levels and 6,364
constraints. The completed transfer has 17 levels and 11 constraints. Neither
declaration contains a named global level in its context, type or body.
To repeat the 3.5.1 comparison on the current backend sources, run the
isolated target in the comparison shell. It builds fresh proof objects and
uses a private installation for this run.

```sh
nix develop .#elpi351 --command make -j8 check-isolated
```

## Relation paths

Import `HoTTM.Infra.Trocq.Bridge` to activate the polymorphic proofs. The bridge registers the forward function of `funext_equiv` using its internal constant. In ordinary mathematics, `funext f g` identifies the homotopy type with the function identity type, and `funext_equiv f g h` extends a homotopy. [Kernel-checked examples](Tests/Integration/FunctionExtensionality.v)

```coq
Trocq Register Funext Equivalence.path_from_homotopy happly_funext.
Trocq Register RelationPaths relation_path path_relation_section.
```

`relation_path_equiv A B` has type `Param44.Rel A B ≃ (A = B)` with HoTTM
equality. Its forward map applies `ua` to the equivalence extracted from the
two directions of a relation. Its inverse transports the identity relation
along a native path. The identity relation, both graph maps, and both Map4
sections use the inductive `HoTTM.Foundation.Equality.eq`. Importing
`Trocq` gives `=` this same meaning. Weak universe rules work before
either registration.

To use an established HoTTM equality `myEquality : A = B` in a transfer,
give its full relation a name and register that name with `Trocq Use`.

```coq
From Trocq Require Import Trocq.
From HoTTM.Infra.Trocq Require Import Bridge.

Definition myRelation : Param44.Rel A B := id_to_param myEquality.
Trocq Use myRelation.
```

For `myEquality := ua e`, the existing lemma `equiv_to_param_graph e`
proves `myRelation = equiv_to_param e`. The adapter also accepts an
arbitrary type equality. [Compiling example](Tests/Trocq/NativePathTest.v)

The native-equality audit checks the transitive kernel dependencies of the
backend's mathematical modules, including the generated rules and the stock
datatype relations. The two matrices also check the globals used by the completed proofs,
their printed universe constraints and their assumptions. `rocq check`
independently rechecks the compiled matrices. One strong transfer runs
strictly above the universe of Corelib's monomorphic `eq_sym`.

The backend source guide describes the section proof and Elpi rule generation.
[Source guide](vendor/trocq/docs/codebase.md) · [Upstream provenance and license](vendor/trocq/MODIFICATIONS.md)

(* `-indices-matter` is a conservative HoTT universe-discipline choice,
   not a known logical consequence of univalence.

   Without it, indexed inductives (notably identity types) may live in
   universes below those of their index types, effectively giving extra
   judgmental resizing / local-smallness behavior.

   Historically, this was introduced because such behavior did not look
   obviously compatible with the intended univalent semantics.  The Coq
   8.5 release notes describe `-indices-matter` as being added "to ensure
   compatibility with the univalence axiom" [1].

   Michael Shulman later described the original concern more cautiously:
   he did not remember an explicit contradiction having been derived;
   rather, having identity types of types in all universes collapse into
   the bottom universe "seemed unlikely to be consistent" [2].

   So the flag is best read as:

     "use the standard predicative HoTT universe discipline"

   rather than:

     "otherwise univalence is known to be inconsistent".

   The current Coq/Rocq HoTT library still requires `-indices-matter` [3].

   If the more permissive rule is consistent, there is no purely logical
   reason to reject it.

   References (links at the bottom):
     [1] Coq 8.5 Reference Manual / release notes on `-indices-matter`
     [2] Michael Shulman, HoTT mailing-list discussion, Dec. 2017
     [3] Current HoTT/Coq-HoTT package configuration
 *)

(* References:

   [1] Coq 8.5 Reference Manual / release notes on `-indices-matter`

   https://coq-distrib.s3-website.fr-par.scw.cloud/V8.5pl3/files/Reference-Manual.pdf

   [2] Michael Shulman, HoTT mailing-list discussion, Dec. 2017

   https://groups.google.com/g/homotopytypetheory/c/RxXqHX8W6Dw

   [3] Current HoTT/Coq-HoTT package configuration

   https://github.com/HoTT/Coq-HoTT/blob/master/coq-hott.opam

 *)

## Higher inductives, truncations, and quotients

Import `HoTTM.Foundation.HigherInductives` for the signature command and mathematical library, or `HoTTM.Foundation.RelationalComposition` for the quotient and relation interfaces. [Documentation and examples](docs/higher-inductives.md)
