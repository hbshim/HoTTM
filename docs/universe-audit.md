# Auditing universe costs

After a complete native build, run the audit without rebuilding HoTTM.

```sh
nix develop --command make check-universes
```

Use `nix develop --command make all` first on a new or changed checkout. The ordinary `make integration` target builds the complete Dune inventory and runs the same controls and comparison. Linux verification requires that comparison to produce JSON in the runner's temporary directory. Neither the per-file build nor the Proof General dependency request runs this scan. The audit uses the project's Rocq 9.1.1, OCaml, Findlib and Python under `-boot -noinit`. Its probes and native plugins compile in temporary directories. It needs neither Corelib nor Elpi.

## Checking minimization

`make check-universes` runs the [ordinary syntax and proof checks](../Tests/Universes/minimization.py)
as well as the existing policy tests and whole-build audit. The driver uses
a disposable directory by default. To compare two builds, run the following
inside each corresponding development shell. Use a fresh output directory
for each invocation.

```sh
python3 -B Tests/Universes/minimization.py --output "$results"
python3 -B tools/universes/audit.py --json "$results/inventory.json"
```

For the language alone, add `--terms-only` to the first command. In
the [term fixture](../Tests/Universes/Automatic.v.in) the first ordinary
definition after the two helpers observes the actual build default. The
test explicitly re-enables the option after this marker in an off build,
so the remaining fixtures check the same two policies in either build.
The [second file](../Tests/Universes/AutomaticUse.v.in) imports the
compiled result. The [session](../Tests/Universes/Session.v.in) runs in
a fresh Rocq toplevel and retracts both declarations and the proof step.
This exercises the prover's undo behavior independently of editor testing.

[Arithmetic](../Tests/Universes/Arithmetic.v.in) compares projections at
variable inputs with explicitly typed calculations, checks proof branches
and list constructors, imports both terminal theorems once and twice and
checks transitive assumptions. The [topology fixture](../Tests/Universes/Topology.v.in)
supplies the 12-position special case, the 26-position unrestricted proof
and a 24-position client. The driver applies the special case to exactly
the client's closed interface and requires Rocq to report the extra
equalities and strict bounds. This negative test can take over a minute.
An interruption leaves the audit incomplete. The final independent kernel
process checks the successful fixtures and their dependencies recursively.

To compare builds, set `HOTTM_UNIVERSES=on` or `off` **before** building
and use the same value when running the tests. Keep a separate
`HOTTM_BUILD_ROOT` outside the source for each build, set before entering
the shell. Run `make -j4 all`, repeat incrementally, then time
`make -j4 integration` and `make -j4 check-kernel` separately.
Changing the build default leaves the five explicit proof steps active.
For the ordinary arithmetic control, use a separate copy without those
five steps. Use the terms-only test on a copy that predates the reviewed
proofs. Keep its original cost inventory and compare the very same
importers. The regression ceilings apply to the reviewed series.

For repeat builds under the same policy, compare `Automatic.log` for the
structural substitution trace and `ordered.txt` for the discharged
`About` output, including ordered instances, constraints, implicits and
transparency. Compare the per-declaration data in `costs.tsv` by name.
Iteration order of dependency rows is immaterial. The full JSON inventory
includes generated helpers outside the test roots. Record the toolchain,
source revision, job count, load and cache state. Rotate the order of
repeated comparisons. Record largest child peak RSS separately from total
elapsed time. Keep discovery costs and repeated conversion apart from
routine compilation and from live editor measurements.

## Reviewing explicit instances

Use the ordinary build for development. It never edits proofs or reading copies. For a deliberate optimization, inspect the discharged declaration with `Set Printing Universes.`, `Set Printing All.` and `Print`. Try the smallest useful instance on a copy. Keep independent inputs free. If an expensive instance recurs with the same arguments, consider binding it once, as `natural_case` does in [absolute multiplication](../Mathematics/Arithmetic/FormalDifferences.v). Charge a separate transparent helper to the comparison if one is needed.

After rebuilding the affected modules, run the position check against that build. The longer command keeps a disposable comparison for review.

```sh
nix develop --command make check-source-instances
scratch=$(mktemp -d)
nix develop --command python3 -B Tests/Universes/Source/instances.py --output "$scratch/source"
```

Inspect `Choices.v`, `positions.log`, `costs.tsv`, `Client.v`, `assumptions.log` and `kernel.log` there. Without `--output` the driver removes the trials. It uses the same imports for each pair. Source-only trials disable the automatic pass locally and omit the independent `Specialize Proof Universes` step. The enabled and disabled trials of the reviewed scripts both retain that step. Neither switch changes the compiled dependencies.

| Case | Source decision |
| --- | --- |
| Singleton with 32 uses | Inference costs 33 levels. Automatic minimization and 32 explicit instances give the same one-level definition. Keep the inferred source. |
| `integer_ring` | Keep the 70 positions of `integer_mul_assoc`. Only positions 2 and 20 use `h`. Omission breaks the closed one-level specification. Allowing extra parameters for the experiment gives 54 levels. |
| `abs_mul` | The existing 77-position instance of `abs_nat_product` brings 120 levels down to 52. Writing `abs_nat@{_ _ _ _ 0}` and `abs_neg_nat@{_ _ _ 0 _ 0 0}` brings 52 down to 48. The reviewed step handles the remaining generated terms. Its result retains 18 levels and 16 bounds, with identical type and proof. More explicit instances also gave 18 levels but only 10 bounds. |
| `abs_product` | With the same multiplication proof imported, the unmodified script uses 12 levels before the reviewed step and five afterwards. |
| `fundamental_theorem_of_arithmetic` | Specializing the two visible applications at their observed Set positions and leaving other slots inferred gives 246 levels. The inferred script has 5,271 and the reviewed result 525. The trial changes the ordered context. Keep it out of the mathematical source. |

The [driver](../Tests/Universes/Source/instances.py) checks arity, source positions and order of first use in the abstract type and body. Its controls add a position and swap two proof-only positions. Both orders of the latter still compile. The [native comparison](../Tests/Universes/Source/ordered.mlg) checks binder names, bounds, types and transparent bodies at abstract positions. The [fresh client](../Tests/Universes/Source/Client.v.in) exercises open and closed computations and strict level orders. A changed interface or judgmental law needs separate review. Investigate the upstream change before revising the expectations.

For a dense proof, run `M-x hottm-pg-insert-readable-proof` on the unprocessed declaration and review the diff. The [reading copy](../Infra/emacs/README.md#reading-copies) is explanatory. Its checksum protects manual edits. Resolve ambiguous or edited comments by hand. To check both arithmetic copies without a running editor, set `PGDIR` to the directory containing `proof-general.el` and run the optional batch test.

```sh
emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l Tests/Emacs/hottm-pg-readable-tests.el \
  -l Tests/Universes/Source/readable.el -f ert-run-tests-batch-and-exit
```

The batch check refreshes temporary buffers and fails on a missing, edited or stale copy. A change only to universe positions can leave the reading copy identical. Run the position check too.

## Investigating a change

Investigate every declaration with **more than 100 generalized level positions**. This review threshold leaves the executable CI budgets and the checked baseline unchanged. Look below the threshold for highly reused causes. Record a disposition for each flagged declaration, including generated declarations, and justify the remaining choices by the mathematical inputs, the required computations or a measured client cost. Attribute savings once per declaration between consecutive complete audits. Do not sum overlapping dependency closures.

```sh
scratch=$(mktemp -d)
nix develop --command python3 -B tools/universes/audit.py \
  --explain CutAddition.add_neg --client Differences.preserve_sub \
  --json "$scratch/universe-costs.json"
nix develop --command python3 -B Tests/Universes/check.py --real-trial
```

Supply a unique suffix or the full kernel name. The first command shows the largest declarations and the heads whose instances occupy the most entries in their direct clients. It reports a shortest dependency path to the optional client, then traces up to eight contributors toward the source. Each step prefers changed heads and then the largest exclusive contribution. Follow another branch by rerunning with that head. A dependency path establishes reachability. It cannot predict how many levels a different proof would save.

1. Inspect the first changed declaration on the dependency chain. Check the type, the transparent proof, the generated field family or eliminator and the instance of each influential head. A projection can occur many times with a single instance.
2. Distinguish repeated uses at the same vector from fresh vectors. Check arguments, including implicits. Even identical heads and vectors can carry different witnesses. Follow clients before changing an interface.
3. Compare both strict universe orders, discharged positional applications, open reductions and higher witnesses. Inspect assumptions and recheck the affected clients. See [universe inference](universe-minimization.md) and [elimination and sharing](primitive-elimination.md).
4. Measure compilation, independent kernel checking, peak memory and object size separately, under matched conditions. Expanded counts do not measure the size of a shared kernel term or its checking time.

### How the counts work

The [reader](../Tests/Universes/costs.mlg) enumerates constants, inductive packets and constructors in the loaded kernel environment. The [driver](../tools/universes/native.py) discovers compiled libraries under Dune's `default` directory and the native `Trocq` prefix, including the two alternate test roots. It checks the ordinary Foundation, Mathematics and infrastructure sources, regenerated transfer templates and Rocq's source digests. A missing baseline library or required source fails the check. The build remains responsible for matching objects and plugins to their inputs. Generated declarations need no source entry in a `.glob` file. The file header identifies the library. Source lines are included where the declaration name matches the recorded byte span. Where a matching projection or structure is available, a generated declaration can point back to its owner. Otherwise it keeps its library. Names such as `*_pred` and `*_beta_*` give hints for triage.

* **Levels** count generalized level positions of the abstract context. Constraints count its stored relations, including bounds on level 0. Strict constraints, sort qualities and template contexts are additional JSON fields. Inductive packets and their constructors each expose the block's context. Totals count declaration interfaces, so they can repeat a shared context.
* **Interface** counts distinct abstract positions used in the type. **Body only** counts additional positions in the transparent body. **Constraint only** counts the remaining positions occurring in a constraint. **Unused** is the residual count. These buckets describe occurrences, without solving or merging any levels. Global levels do not count as parameters.
* **Entries** count the lengths of universe level vectors at reference occurrences, including implicits, cases and primitive arrays. A primitive projection without a stored vector adds a dependency with zero entries. Types and bodies are counted separately. A shared subterm contributes its expanded multiplicity. The reader traverses each physically shared node once and propagates multiplicities. It performs no unfolding.
* **Edges** give the side, reference, number of uses, distinct full instances, entries and exclusive levels. An exclusive level occurs only at this head on this side among visible terms. Bounds can still relate it to others. The count is a diagnostic, never permission to specialize. Case and inductive occurrences are charged to the inductive. Full instance equality includes sort qualities.
* **Unavailable** body counts are JSON `null` or baseline `-`. Opaque proofs are never forced. Body-only, constraint-only, unused and exclusive attribution are unavailable for those proofs. A constructor, inductive or axiom has no transparent definition to inspect. The separate kernel and assumption checks remain necessary.

Use `--top N` to change the ranking length. The JSON contains the baseline digest, library-to-source map, every declaration and edge, direct client totals, distributions, changes, positive drift and findings. It omits timings and machine paths. The terminal reports elapsed time separately. The standard comparison exits unsuccessfully for a failure or an incomplete audit. Review findings alone leave the exit status successful.

## Budget and baseline review

The initial sample at `718da4b8` had 21,664 declarations in 325 libraries, including 142 opaque proofs. The following quantiles use available observations only. Pairs in the last four columns give inclusive review and failure thresholds. The [policy](../tools/universes/policy.py) is the executable specification.

| Metric | Median | 95th | 99th | New | Relative floor | Absolute growth | Cumulative growth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Levels | 3 | 51 | 2,292 | 64 / 256 | 16 / 64 | 128 / 512 | 512 / 2,048 |
| Constraints | 2 | 72 | 2,395 | 96 / 384 | 24 / 96 | 192 / 768 | 768 / 3,072 |
| Interface | 3 | 28 | 413 | 32 / 128 | 8 / 32 | 64 / 256 | 256 / 1,024 |
| Body only | 0 | 11 | 998 | 32 / 256 | 16 / 64 | 128 / 512 | 512 / 2,048 |
| Constraint only | 0 | 0 | 2 | 4 / 16 | 2 / 8 | 8 / 32 | 32 / 128 |
| Type entries | 8 | 268 | 2,257 | 256 / 1,024 | 64 / 256 | 512 / 2,048 | 2,048 / 8,192 |
| Body entries | 16 | 1,494 | 20,807 | 2,048 / 16,384 | 512 / 4,096 | 4,096 / 32,768 | 16,384 / 131,072 |

The upper tail spans orders of magnitude. New-declaration warnings start near the upper few percent or above the ordinary small counts. Failures select substantial additions well below the largest incumbents. Existing declarations trigger at 25% growth for review or 50% for failure once the corresponding floor is met. Absolute growth also triggers independently. Cumulative growth sums positive deltas against the fixed baseline, including new declarations. Reductions elsewhere cannot cancel them. Losing transparency fails. Removing a declaration appears in the change list. Interface compatibility and preservation of level independence need their own mathematical tests. A count decrease alone establishes neither.

Generate a candidate only after diagnosing the changes. Use a new file and give a specific reason describing the affected declarations, why the extra choices are necessary or what justified the savings, and which clients establish the intended behavior.

```sh
scratch=$(mktemp -d)
nix develop --command python3 -B tools/universes/audit.py \
  --candidate "$scratch/candidate.tsv" --reason "$review_reason"
diff -u Tests/Universes/baseline.tsv "$scratch/candidate.tsv"
nix develop --command python3 -B tools/universes/audit.py --baseline "$scratch/candidate.tsv"
```

Set `review_reason` before running this example. Review the entire diff, including removed libraries and generated rows. The first line binds the schema, reason and sorted counts with SHA-256. This detects accidental edits. Review establishes acceptance. The generator refuses an existing destination. There is no automatic rebase, skip list or timing exception. An exceptional increase requires an explicit, justified change to the [baseline](../Tests/Universes/baseline.tsv) through ordinary source review. A candidate run performs no comparison. Recheck the accepted tree with the default command.

### First comparison after the language migration

The [reviewed inventory](../Tests/Universes/baseline.tsv) includes 21,835 declarations
from 326 libraries. Against the earlier calibration sample, the sum of
generalized levels fell from 5,911,909 to 5,131,522. Transparent body entries
fell from 94,358,500 to 30,221,465. Type entries grew from 4,015,783 to
4,077,822. The comparison counts increases separately so that decreases
elsewhere cannot mask a regression.

The fourteen initial failures comprise two cumulative totals (interface
levels and type entries), two costs for the shared square comparison and
ten costs for new tests. The following changes account for them.

- In [Groupoid](../Foundation/Groupoid.v), `compare_squares` has a large
  dependent signature and a body with 80,463 entries. Counting the helper,
  `ordinary_cells` and `groupoid` together gives 144,375 body entries,
  compared with 377,796 for the two original callers.
- [Cone reconstruction](../Tests/Integration/CategoricalAlgebra.v) checks
  definitional equality on objects and arrows for arbitrary input. These
  two equality types account for 82,468 type entries. The
  [globular test](../Tests/HIT/Globular.v) checks a section with a smaller
  motive over a fixed carrier and preserves its supplied boundary.
- Four [reduction laws](../Tests/Integration/ModularTransfer.v) check the
  map and three operations on representatives with both moduli variable.
  Each test retains 407 constraints. The homomorphism itself went from
  1,245 to 77 generalized levels by using the operations of its two rings.

The comparison also flagged the single instance of the real bracket
construction discussed below. The thresholds are unchanged. Use the same
review process for later proposed increases.

## What can be shared safely

The optional [native helper](../tools/universes/share.ml) exposes `share_arguments` to Ltac2 and `share_exact` to proofs. Use `share_exact? term` to preview the saving or see why the term stays unchanged. It considers one elaborated application, including generated structure literals. It chooses the most profitable group of identical sibling arguments and introduces a transparent let. Its cost calculation includes the type of the let. It requires matching arguments and instances, no new levels or qualities in the annotation, syntactic recovery by substitution, and kernel typing in the current universe graph. It leaves the caller's evar map alone. It skips unresolved terms, unsupported witness syntax, more than 256 arguments, over 4,096 visited nodes or a nonpositive saving. It never guesses that separately inferred instances should coincide.

Try it in the development shell. This example gives a generator one open witness to use in three fields. The [executable controls](../Tests/Universes/Controls.v.in) also exercise unequal arguments, fresh instances and open computations.

```sh
scratch=$(mktemp -d)
python3 -B tools/universes/sharing.py "$scratch/helper"
cat > "$scratch/Client.v" <<'ROCQ'
From HoTTM.Foundation Require Import Equality.
Require Import Share.
Structure Three (A : Type) := left : A; middle : A; right : A.
Definition copies@{i |} {A : Type@{i}} (x y : A) (p : x = y) : Three.Three@{i} (y = x).
Proof.
  let w := constr:(p⁻¹%_eq) in
  share_exact (@Three.literal@{i} (y = x)
    {| left := $w; middle := $w; right := $w |}).
Defined.
Example recover {A : Type} (x y : A) (p : x = y) :
  Three.right (copies x y p) = p⁻¹%_eq := refl _.
ROCQ
OCAMLPATH="$scratch/helper:$OCAMLPATH" rocq compile -q -boot -noinit \
  -R "$TROCQ_PREFIX/Ltac2" Ltac2 -R "$TROCQ_PREFIX/Trocq" Trocq \
  -R "$DUNE_BUILD_DIR/default" HoTTM -Q "$scratch/helper" "" "$scratch/Client.v"
```

The control preserves computation on variables and removes one of six entries. The deliberately inflated example repeats a 130-entry instance 130 times. The gate rejects 16,901 body entries and accepts the factored 131, both at one generalized level. Two independently inferred applications instead retain 259 levels. Choosing one witness explicitly gives 130. Only the author can decide when a single choice belongs to the mathematics. Repeated occurrences of the same head at different levels, different arguments at the same instance and a tie in annotation cost all remain intact. The helper is opt-in and has no effect on ordinary elaboration, the kernel or deployed plugins.

### The transparent real-number trial

The [replay](../Tests/Universes/RealTrial.v.in) uses the proof of [CutAddition.add_neg](../Mathematics/Analysis/CutAddition.v) from `718da4b8`. Its type references 25 abstract levels. The body adds 6,897. One call of [LocatorSearch.classical_brackets](../Mathematics/Analysis/LocatorSearch.v) carries 6,900 entries, with four interface levels and 6,896 additional body levels in the callee. The replay introduces `Local Monomorphic Definition fixed := LocatorSearch.classical_brackets.` and changes that one call to `fixed x`. The caller then has 26 levels and 1,310 body entries instead of 6,922 and 8,210. The helper still stores the 6,900-entry reference. The local choice stops those auxiliary positions from propagating at every use. It changes the available choice of instances, so the automatic helper does not apply this transformation. [Precision](../Mathematics/Analysis/Precision.v) makes an analogous explicit design choice for concrete rational data.

At that revision `CutAddition.group` used two distinct instances of `add_neg` carrying 13,844 entries. The chain through `Differences.cancel` reached `Differences.preserve_sub` with 41,488 parameters. Inspect the first consequential application, then measure the consumers again. Matching assumption lists and a lower count cannot establish judgmental equality at previously independent instances.
