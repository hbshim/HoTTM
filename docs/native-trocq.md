# Native Trocq

## Build boundaries

The ordinary build compiles the [native transfer theory](../Infra/Transfer/README.md).
Run `nix develop --command make -j6 all integration check-kernel` from a fresh checkout.
The default and interactive shells use Rocq and its runtime without a Rocq-Elpi package.
The [build guard](../tools/live-build.py) builds Ltac2 from the installed **sources**, checks
the plugin installation and compiles the prefix through equivalences. It then builds
the 27 Trocq modules against those exact objects. The installed Rocq tree stays unchanged.
All active Dune theories set `(stdlib no)` and give the same explicit `-boot` paths
to the scanner and compiler. The first scan of the early foundation can report missing
Trocq imports in the later bridge while the provisional Trocq directory is empty.

The [cache regression](../Tests/Integration/check-file-build.py) exercises an unfinished
bootstrap proof, restored modification times, changes to the foundation and backend,
replacement of an installed library, lock contention and incremental reuse.
The prefix manifest covers Ltac2 and Trocq. The build checks its contents and reloads
the compiled transfer library before using it. Early proofs see only the rebuilt Ltac2
library and an empty transfer directory.

The historical Elpi implementation can be exercised separately with
`nix develop .#comparison --command make -j6 check-comparison`. This explicitly selected
suite uses [the older sources](../vendor/trocq/) and a disposable installation. It
has the same logical root, `Trocq`, so keep the two sets of compiled clients separate.

The standalone checks run from the repository root with the pinned toolchain.

```sh
nix develop .#native --command make check-bootstrap
nix develop .#native --command make check-native
nix develop .#native --command make check-native-mathematics
```

Each command includes the preceding work. For a single complete run use the last command. The [bootstrap driver](../Tests/Trocq/check-bootstrap.py) builds seven plugins (predicates, rewriting, univalence, transfer, higher inductives, the optional declaration language and editor discovery) with the Rocq runtime and Zarith visible, checks their Findlib paths, recursive package dependencies and compiled units with `ocamlobjinfo` and checks that neither `elpi` nor `rocq-elpi.elpi` resolves. It clears `COQPATH` and `ROCQPATH`. The compiler runs with `-boot -noinit` and the independent checker uses `-boot`.

The driver rebuilds the 38 installed Rocq 9.1.1 Ltac2 source files in a temporary tree. Only two lines change. `Init.v` loads the classic tactic plugin directly. `Notations.v` requires the local initialization and supplies the failing forward declaration of `easy`. This preserves the unavailable tactic behavior and leaves the installed tree alone. A small client checks the proof mode, a call into Ltac1, synthetic equality, negative imports, assumptions and loaded libraries. The first kernel pass covers 38 Ltac2 modules, 29 unmodified HoTTM sources and that client.

With `ROCQLIB` set, [source discovery](../tools/native-ltac2.py) reads only
`user-contrib/Ltac2/*.v` there. For an installation without a configured library
root the fallback `rocq c -where` checks for the installed prelude. The standalone
compiler, dependency scanner and independent checker run under `-boot` with an
empty library directory. The Dune isolation check uses an empty `ROCQLIB` too.
Rocq 9.1.1 rejects `rocq c --config` in this environment because it looks for
`theories/Init/Prelude.vo`. Dune can then warn that it skipped the installed
theories. The explicit load paths remain available. No placeholder prelude is
created. The Rocq runtime and its native tactic plugins are still required.

The [native build](../Tests/Trocq/native_build.py) uses the [licensed Gallina sources](../Infra/Transfer/README.md) and the [OCaml generator](../Infra/plugin/trocq_generate.ml). To inspect the 27 generated sources alone, run `python3 -B tools/native-transfer.py NEW_DIRECTORY`. Generation needs only the native sources. The [native regression inputs](../Tests/Trocq/NativeFixtures/README.md) are independent of the comparison installation.

The generator supplies class records, forgetful projections, identity and converse witnesses, paired rules for functions and universes, and class dispatch. Rocq checks the generated terms. Relation records preserve the original invariant universe parameter. Allowing a cumulative lift changed the constraints inferred for the arithmetic transfer client. The negative test in [NativeDerivation](../Tests/Trocq/NativeDerivation.v.in) fixes two strictly ordered levels and requires the direct lift to fail.

The [Dune check](../Tests/Trocq/native_dune.py) sets `(stdlib no)` and gives both the dependency scanner and compiler the private load paths. Without this setting, Dune supplied a mapping for Corelib even under `-boot`. The check repeats compilation, toplevel use and kernel verification after an edit. The [editor check](../Tests/Trocq/native_editor.py) queries completion and declaration types and rebuilds representative outlines in fresh compiler processes. The [batch Proof General test](../Tests/Emacs/hottm-pg-native-tests.el) exercises the actual editor launcher and restart with a disposable client. See the [editor instructions](../Infra/emacs/README.md#guard-and-preparation-tests). Verification in an existing user session is separate.

The mathematics check adds the cumulative foundation, the mathematics tree, the transfer client and all the integration, structure namespace and HIT clients. It generates the arithmetic cases, checks the manual and extracted guides and runs [the full HIT audit](../Tests/HIT/audit.py) against the isolated load path. The [ordinary rewrite controls](../Tests/Integration/SyntheticRewrite.v) register their own test equality for Rocq’s tactics. The [separate interoperability check](../Tests/Trocq/check-native-interop.py) also checks both controls with stock Corelib equality. The independent kernel checks limit the bootstrap and transfer stages to the four univalence assumptions. The mathematics stage also permits `Logic.lem` and the two free equality groupoid assumptions. Missing expected assumptions, extra assumptions and unsafe kernel features fail the checks.

The native manual uses `Trocq Derive` for the two examples that otherwise call Elpi. The comparison backend checks its historical name collision on a second registration. The native version verifies that one witness can be labelled and locally registered as a default, that it computes as supplied and that the default disappears on section closure.

## Dune project check

The [project check](../Tests/Trocq/native_project.py) builds a separate copy of the existing Dune theories. It starts with the original mathematical sources, fresh plugins and Ltac2 compiled from source. It keeps each theory’s name, module list and mathematical dependencies. It uses the checked-in Dune stanzas and an empty private prefix. The original checkout and its cache remain unchanged.

```sh
nix develop .#native --command make check-native-dune
nix develop .#native --command python3 -B Tests/Trocq/native_project.py --full
```

The short check builds the foundation, a transfer client, the graph walkthrough, synthetic rewriting and the transfer tutorial. The full check also requests the project default and all executable guides. Both recompile and replay a disposable client after an edit through `dune rocq top`, then check the compiled libraries independently. Use `--keep NEW_DIRECTORY` to retain the Dune project, installation and build directory together.

Build the Trocq theory against the exact compiled prefix that Dune will give the bridge. Mixing a standalone installation with a fresh Dune prefix caused an inconsistent-assumptions error on `HoTTM.Foundation.Notations` even with identical mathematical source text. The Dune check first builds through `Equivalence` and `TrocqPointwise`, compiles the 27 transfer modules against those objects, then continues from the bridge. The two installations remain separate.

## Explicit graphs

```rocq
From HoTTM.Infra Require Import TrocqBridge.
Trocq Map Definition forget (C : Category) : QuiverH := Category.quiver C.
Trocq Map Category.quiver as cat_graph.
Trocq Print Graph Category.quiver.

Definition underlying (C : Category) : QuiverH.
Proof.
  let r := trocq_graph constr:(forget) in
  trocq_relation $r in C as Q. exact Q.
Defined.
Example underlying_computes : underlying = Category.quiver := refl _.
```

`Trocq Map Definition` installs a transparent graph when the definition completes. For an existing map, give the graph its own name with `as`. The optional `after n` fixes the first `n` elaborated binders, including implicit parameters. The next arrow must have a nondependent codomain. Graph lookup checks the projected function against the supplied instance. It fails on ambiguous imports or an incomplete parameter prefix. Supply the chosen witness directly to resolve an ambiguity.

The graph of a function has strength `40`. Its converse has strength `04`. Both contain the same function. To compute a reverse action, supply evidence such as a chosen section. [MapLifecycle.v](../Tests/Trocq/MapLifecycle.v) exhibits two sections of the same map with different reverse computations. It also checks sections, local registrations, functor substitution, failed declarations, abort, imports and ordered universe instances.

## Native transfer

The [Ltac2 interface](../Infra/Transfer/TrocqLtac2.v) calls the [OCaml translator](../Infra/plugin/trocq_translate.ml). A goal transfer requires `01` for the map back to the original goal. A hypothesis transfer requires `10`. An arrow reverses the domain direction. A dependent product also needs relatedness evidence for the indices. The [class rules](../Infra/plugin/trocq_class.ml) state the two requirements separately.

`Trocq Use` supplies defaults. `Trocq RelatedWith` supplies a named choice. Matching explicit labels are considered in the given order. A target can disambiguate default witnesses with different targets. For an arrow or dependent product, the requested domain guides selection of its witness. The requested fiber is then instantiated at the target variable. [The abstraction client](../Tests/Trocq/NativeAbstraction.v.in) checks both selections. It also passes nested functions to operations with arbitrary relations. The translator abstracts the target argument in the new function and all three arguments in the compatibility proof. Each trial starts from the same evar map. The proof commits a unique successful trial. `trocq?` displays the proposed goal and action without committing that trial. `Trocq Coercion On` and `Trocq Coercion Off` control a separate optional hook invoked after ordinary Rocq coercions.

Use `Trocq Weakenings graph empty_graph.` when callers need the individual
projections by name. For each witness the command declares its strict weakenings,
including those of displayed relations, without adding default candidates.
A collision rejects the command. [Signed rings](../Mathematics/Arithmetic/IntegerComparison.v#L162)
and [formal division](../Mathematics/Arithmetic/EuclideanDomain.v#L194) retain
their 73 public projections. The [arithmetic audit](../Tests/Integration/check-arithmetic.py)
checks their assumptions with the original declaration inventory. Ordinary uses
of `Trocq Use` and `Trocq RelatedWith` weaken a selected witness at the point of use.

The native `Trocq Derive` reads checked constructors of public, uniform, nonindexed polynomial inductives. The supported fields are type parameters, direct recursive occurrences and closed types with one visible derived class-`44` lift. For example, the binary family of a container holding a choice uses the already derived relation on choices. The generated methods retrieve its forward and backward operations, including both section laws. [The generator](../Infra/plugin/trocq_inductive.ml) constructs the binary family and all 36 lifts. Each direction computes by recursion. In each constructor branch the section proof first eliminates the graph path with its source fixed, then eliminates the comparison identifying the recovered witness with the supplied witness. This works with several recursive fields. [The fresh client](../Tests/Trocq/NativeDerivation.v.in) uses a binary tree and includes rejection tests. For a supplied binary family, use `Trocq Derive Box using Related.` Add `as prefix` before `using` to name the lifts. The term checker verifies the constructor clauses when checking the generated maps and section proofs. [Template and binary family examples](../Tests/Trocq/NativeTemplates.v.in) check independent template parameters, a supplied relation with different constructor names, idempotence and failed registrations. Mixed rigid and template parameters are rejected. Indexed vectors use the existing hand-written rule and the successor comparison in [Param_nat.v](../Infra/Transfer/generic/Param_nat.v).

## Regression coverage and remaining migration

- [Class and function checks](../Tests/Trocq/check-native-rules.py) enumerate all 1,296 ordered pairs, check relation preservation for 400 accepted weakenings, reject the other 896 and exercise 36 converses and 72 function rules.
- [The parity clients](../Tests/Trocq/native_clients.py) reuse the existing mathematical tests. The [native audit](../Tests/Trocq/native_audit.py) reloads the compiled libraries and checks references in types, constructor declarations, transparent terms and opaque proofs. Every referenced mathematical object must belong to the inspected libraries. No Elpi registration or foreign-equality exception applies. The old Corelib universe name is available only in the comparison run. The native client uses a rigid lower bound and checks that Corelib cannot be imported.
- The upstream datatype declarations exercise direct recursion, closed fields, three parameters and empty types. The [test adapter](../Tests/Trocq/native_clients.py) retains the public judgments in `test_Relnm`, `test_mapn` and `test_map4`. The six one-way packages use only the indicated class. The forward section law `I_mRRmK` identifies the reconstructed witness with the original one. Neither direction assumes proof irrelevance.
- The strong function tests check the two extensionality instances and the beta witness. The 36 sort tests check assumptions at each strength. The upstream unit tests exercise label order, variance, dependent operation witnesses and the coercion switch. Three upstream open-goal tests have unfinished inputs. Their isolated copies bind those inputs in a section and retain the original aborted goals.
- The [graph translator](../Infra/plugin/hit_graph.ml) is independent of relational search. It generates the free equality groupoid presentation, dependent and ordinary eliminators and computation laws. The existing [HIT audit](../Tests/HIT/audit.py) checks declarations, malformed inputs, printing, private elimination and kernel assumptions.

## Symmetry and constructor injection

After `Trocq Derive I.`, `Trocq Derive Symmetry I.` constructs the converse on
binary witnesses, proves its double application recovers the original witness
and packages the converse with its right inverse. For a closed field first
derive symmetry for the field type. A recursive occurrence uses its induction
hypothesis. The proof keeps the supplied witnesses, including nontrivial paths.

`Trocq Derive Injections I.` supplies each field projection with defaults for the
other constructors. It applies that projection to an equality between constructor
applications. The accompanying section lemma recovers the corresponding input
path from their composite congruence. The [eleven-type matrix](../Tests/Trocq/NativeAuxiliary.v.in)
also checks the recursive list case at variable inputs and the constructor
computations by reflexivity. These commands cover the same polynomial fields
as the main derivation. Symmetry uses the default names of the relation and lifts.

## Optional stock interoperability

The [stock client](../Tests/Trocq/check-native-interop.py) explicitly loads Corelib in a separate process after a native build retained with `--keep`. Run `python3 -B Tests/Trocq/check-native-interop.py --native "$NATIVE"`. This client checks 360 registrations, 391 compiled universe contexts, the two universe instances in each of eight pairs and a strong transfer through a recursive tree. The stock comparison suite separately exercises the old Elpi template diagnostic. The independence checks never call this client.

## Comparing installations

The [interface comparison](../Tests/Trocq/compare-interfaces.py) runs a common client
in two processes. It reads the closed universe contexts of 36 converse, 72 function
and 36 universe rules. Each backend must check each set of 144 signatures, with
the stated universes and constraints. It also compares the printed interfaces,
assumptions and transparency of a dependent transfer, two uses of univalence and
two graph computation laws. The ordinary path action uses transport. With a
specified equivalence the reverse action computes to its inverse by reflexivity.

There is a source compatibility limit. Compared with the earlier Elpi build,
86 of the 144 rules have a different number of universe parameters. The comparison
tests uses by type, leaving the rule's own instance to inference. It lists every
changed arity for callers that specify that instance positionally.

An independent check places the input carrier, its relation, the two list carriers
and the resulting relation at five strictly increasing levels. All 36 list rules
must typecheck. The [inductive generator](../Infra/plugin/trocq_inductive.ml)
keeps the result level explicit. Minimizing it to the level of the input relation
would reject this client even at strength `00`. The original relation stays
invariant. [A recursive tree](../Tests/Trocq/NativeDerivation.v.in) checks both
the raised result and computation at a leaf.

To retain a source-only build for inspection, choose a new private build directory. In the native shell run the first command below. Run the next two with an independently compiled historical installation, its plugin paths and its own bridge on the ordinary load path. Set `NATIVE` to the same absolute path in both shells.

```sh
python3 -B Tests/Trocq/check-bootstrap.py --mathematics --keep "$NATIVE"
python3 -B Tests/Trocq/compare-interfaces.py --native "$NATIVE"
python3 -B Tests/Trocq/measure-native.py --native "$NATIVE" --rounds 4 --dune
```

The [measurement driver](../Tests/Trocq/measure-native.py) uses identical source texts, filenames and logical module names in fresh processes. It discards one warm-up pair per workload and alternates order. Each JSON line gives the samples and medians for elapsed time, CPU time, peak resident memory and output size. Startup, import, eight dependent transfers, graph import and four graph declarations are separate workloads. The timings include imports. With `--dune`, each trial also starts a fresh two-file client of the compiled libraries, repeats an unchanged build, adds a second transfer to the client and replays it through `dune rocq top`. Dune caching is disabled. The reported child maximum for Dune is separate from total machine memory. These are client build and toplevel timings. For interactive measurements run the [same batch script](../Tests/Emacs/measure-transfer.el) on two prebuilt private copies. Set `PGDIR` to the Proof General source directory and `SCRIPT` to the absolute path of the measurement file. Use each copy’s own environment and launch the script from its root.

```sh
HOTTM_PG_TEST_ROOT="$PWD" emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l "$SCRIPT" -f hottm-measure-transfer
```

Each sample runs from submission to the accepted boundary in Proof General. The initial import includes guard preparation and prover startup. Later submissions use the same live process. Discard the warm-up pair and alternate order as for compiler measurements. These tests run without the user's graphical editor session.

### Measurements at the native transition

These measurements compare the historical backend with the native build
before the later extensions to higher signatures and declaration syntax.
Both used the same pinned Rocq 9.1.1 and OCaml 4.14.4 tools on one host,
with separate caches. The table gives medians of four paired observations
after warm-up. Wall times are milliseconds. Memory is the child maximum
resident size in MiB.

| Client | Historical time | Native time | Historical memory | Native memory |
| --- | ---: | ---: | ---: | ---: |
| Compiler startup | 37.5 | 35.8 | 26.2 | 26.5 |
| Transfer import | 263.4 | 91.0 | 416.1 | 118.1 |
| Eight dependent transfers | 667.1 | 139.3 | 451.3 | 229.9 |
| Graph import | 255.1 | 118.9 | 422.9 | 139.5 |
| Four graph declarations | 367.5 | 178.4 | 459.2 | 251.4 |
| Cold two-file build | 824.9 | 423.9 | 466.0 | 190.7 |
| Unchanged two-file build | 41.8 | 38.5 | 23.8 | 23.2 |
| Edited client | 466.7 | 274.6 | 460.8 | 157.4 |
| Dune toplevel | 424.9 | 150.1 | 464.8 | 157.5 |

For the eight transfers, median CPU time changed from 655.0 to 133.4 ms
and the object from 6,744 to 6,557 bytes. The graph client produced
47,745 bytes on both installations. In fresh batch Proof General sessions
the median guarded import took 1,462 and 1,427 ms respectively. Transfer
in the running session took 59.85 and 18.39 ms. Graph declaration took
27.70 and 24.47 ms.

The whole development gave a different result. A single concurrent pair
of `make -j4 all` runs from empty caches took 889.4 and 1,102.1 seconds
respectively, with 1,838.8 and 1,959.8 CPU seconds. The largest child
reported 4.37 and 7.97 GiB. An unchanged rebuild took 1.64 and 6.95 seconds.
Appending `Check Family_rect_beta_tile.` to the same disposable walkthrough
and rebuilding took 3.16 and 2.50 seconds. These observations include
the different bootstraps, workflow checks and contention between builds.
They do not establish a general build speedup or isolate a single cause
of the cold-build difference.

## Limits

A successful kernel check covers the supported mathematical clients and does
not establish equivalence of every older generated universe context or every
derivation invocation. Mixed rigid template parameters and general indexed
derivation still require explicit evidence. The historical implementation remains
available for comparison. A batch editor replay checks a fresh session. Activation in an existing session and independent provisioning require their own checks. The [higher inductive guide](higher-inductives.md) describes the supported signatures and their verification.
