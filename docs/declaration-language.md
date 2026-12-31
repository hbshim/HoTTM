# Declarations and universe levels

## Choosing a declaration

Every mathematical import activates the same grammar. [BasicTypes](../Foundation/BasicTypes.v)
loads it before `Sig`. [Equality](../Foundation/Equality.v) defines the two
bundles immediately after the primitive identity and its notation. Their
witnesses need that identity. The numeral bridge already depends on
`BasicTypes`, so keeping the one identity in `Equality` preserves the
registrations and canonical names without a cycle. Before this point
the bundle spellings fail to resolve. They never select kernel sorts.

`PointwiseEquality`, `Quiver`, `Category` and `Groupoid` export these
interfaces without loading a graph realization or higher cells. The
[combined import](../Mathematics/Language.v) is a convenience for working
with closure proofs and higher attachments.

```rocq
From HoTTM.Mathematics Require Import Language.
Structure Need (A : Type) (x y : A) := given : x = y.
Inductive Stretch (A : Type) :=
  | east : Stretch A | west : Stretch A;
  line : A → east = west.
```

A value of `Need A x y` contains a chosen equality. Its projection returns
that equality by reflexivity. In `Stretch A`, each `a : A` generates an
equality from east to west. A function out of the type needs a method for
every such equality. [PublicSyntax.v](../Tests/HIT/PublicSyntax.v) checks the
projection, both sorts of computation, a preview, an empty family and a
nullary point. In this grammar a leading bar introduces alternatives within
a group. A semicolon starts a new group. A joint list of fields follows
the rules of [Structure](ProdInductive.md).

The [parser](../Infra/plugin/hottm_language.ml) sends `Structure` to the
flat structure command. An explicit arity and one group of typed
constructors select ordinary `Inductive`. Every alternative must specify
its result. A new group after a semicolon selects the
[higher command](higher-inductives.md). A point-only presentation without
an arity also requests named computation rules. `Inductive?` previews a
higher presentation. The long form `Higher Inductive` remains useful for an
indexed point-only presentation with named methods, as in
[the dependent tree](../Tests/HIT/Polynomial.v). A mutual block of ordinary constructor
lists uses Rocq’s simultaneous positivity check. Use `CoInductive` for ordinary
coinduction. A public sentence declaring a native record, class or variant
is rejected, including under the controls in the [parser audit](../Tests/HIT/audit.py).
Plugin-generated declarations go through Rocq’s internal vernacular entry.
The guard is active on `Require`, including a transitive load. It does not restrict code
executed by a different plugin, or change the kernel, instance registration
or canonical structures. [Scope tests](../Tests/HIT/Unimported.v)

## Transparent definitions

After parsing an ordinary `Definition f ... : T := t.`, the public entry
can check a smaller universe context before registering the term. In a
module use `Local Unset HoTTM Minimize Universes.` to keep the original
inferred vector. The default excludes explicit universe declarations,
interactive proofs and generated commands. A separately reviewed proof
can request `Specialize Proof Universes 2000000.` after solving every goal
and before `Defined.`. This requests a specific change to the proof’s
instances and needs its own computation tests.
[Eligibility, validation and budgets](universe-minimization.md#Automatic%20minimization)

## Predicative bundles

`Prop@{u}` elaborates to `HProp@{u}` and `Set@{u}` to `HSet@{u}`. Each
bundle lives one level above the universe of its carriers. Write `Type@{0}`
for the least predicative universe. The bundles `Prop@{0}` and `Set@{0}`
classify propositions and sets with carriers in that universe. Bare `Prop`
and `Set` infer their carrier levels. Neither is a level. A command such
as `Set Printing Universes.` keeps its usual meaning.

After the language loads, replace the old level spelling `Set` by `0` in
instances and constraints, including `Type@{max(0+1,u0)}` and
`@Sig.lift@{0 u0 u0 h}`. For example, the integer ring is declared at
`integer_ring@{h | 0 < h} : CommutativeRing@{0}`. Its use at a chosen
upper level is `integer_ring@{h}`. Only the single token `0` denotes a
fixed level. A declaration binder still introduces a name. The zero in
a term follows the ordinary numeral rules. Before activation, Rocq uses
its native syntax.

The grammar maps the token to Rocq’s existing least level. The term
printer marks that level in sorts, successors, maxima and instances.
Rocq 9.1.1 prints the constraint comment below an `About` signature
independently, for example `(* h |= Set < h *)`. Raw universe graphs,
kernel diagnostics and the error for a level in a quality slot can also
use `Set`. Read it as `0` there. These native reports bypass the term
printer. `SProp` and `Type@{Prop}` are rejected.
Kernel elimination sorts appear as diagnostic markers in private schemes.
They have no corresponding mathematical term syntax. Explicit reference
instances also reject native `Prop` and `SProp` qualities. Request
`Sort Type` when generating an elimination scheme. The four private
specializations for `EqualitySquare_ind`, `EqualitySquare_sind`,
`EqualityCube_ind` and `EqualityCube_sind` mirror the kernel-generated
aliases of ordinary families. Only those definition headers in their
declaring modules can use the corresponding native quality. The guard
resumes at the next command, including after a failed parse.

For `P : Prop@{u}`, the two routes to its carrier agree by reflexivity.
The map to a set is `set_of_prop`. For a set `S`, `S = T` is an equality
of **bundles** when `T` is another set. The type of these identifications
is a set at a suitable higher level. It need not be a proposition.
For elements `x y : S`, the equality `x = y` is a proposition.

```rocq
Section Examples.
  Universes u v.
  Constraint u < v.
  Context (S T : Set@{u}) (x y : S) (X : Type@{u}).
  Definition paths : Prop@{u} := x = y.
  Definition families : Set@{u} := X → S.
  Definition codes : Set@{v} := S = T.
  Fail Definition bad : Prop@{u} := Two.
End Examples.
```

The packing hook runs when ordinary conversion and coercions leave a
specific expected bundle. It uses carrier witnesses, closure under dependent
products and equality, the set of propositions and the groupoid of sets.
It checks the whole term at the requested level. It never inserts a
truncation. For a type with a separate local proof, give the proof in a
literal explicitly. The hook does not search arbitrary local hypotheses.
[BundledUniverses.v](../Mathematics/BundledUniverses.v) identifies the
bundles with the corresponding truncated types and proves the closure
results. [Predicative.v](../Tests/HIT/Predicative.v) checks open reductions
and rejects a missing proof, a level that is too small and several false
closure rules. The audit prints and reparses bundle terms using canonical
names. It checks conversion by reflexivity, allowing inferred auxiliary
proof levels to be fresh.

## Declaration levels and computation

[DeclaredLevels.v](../Tests/HIT/DeclaredLevels.v) fixes independent levels
for the base and displayed field of a structure, and for a graph label and
its carrier. Inspect the `About` output after section discharge.

| Declaration | Universe context and computational check |
| --- | --- |
| `Span@{u v}` with fields `point : X` and `fiber : Y point` | Lives in `Type@{max(u,v)}`. Both levels remain independent in the two projections and both field predicates. The eliminator adds an unconstrained motive level. Both strict orders of the field levels compute. |
| `Bridge@{u h}` with a generating edge for each `x : X` | The label level satisfies `u <= h`. The free equality groupoid realization places the edge labels in the carrier universe. A strict reverse order fails. |
| `Bridge_rect@{u h m k}` | A displayed lift needs a common upper level `k` with `h <= k` and `m <= k`. There is no ordering constraint between carrier and motive. |
| `Bridge_rect_beta_line@{u h k m}` | This rule places the upper level before the motive level. The same carrier admits `m < h` with `k = h` and `h < m` with `k = m`. Both laws return the chosen method. |

The leading `@` on a literal makes parameters explicit. The suffix
`@{…}` chooses universes. Explicit declarations of graph levels and carrier
sorts apply to the graph fragment. Higher attachments use their own
inferred instances and the [fixed-carrier probes](../Tests/HIT/CellUniverses.v).
A higher comparison with shared levels does not establish a resizing principle.

### Higher towers

[Globular.v](../Tests/HIT/Globular.v) checks two distinct three-dimensional
methods and a four-dimensional method on variable inputs. At the fixed
instance `Chamber@{h k h k h h h}` the first level is the height and the
second strictly bounds it. The lower attachment uses the third and fourth
levels. The remaining three levels may be chosen at the height. Likewise
`Galaxy@{h k h k}` fixes the label at the height. For `l < h < k`, a target
in `Type@{l}` fits by cumulativity. The section, point computation and top
law in the test retain the supplied methods.

The [tower generator](../Infra/plugin/hit_globular.ml) currently specializes
the motive, alignment and attachment operations to a common height. At
this fixed carrier `@Galaxy_rec@{h k h k} A U` with `U : Type@{k}` would
require `k <= h`. Raising the entire instance changes the source of the
displayed family. The tests reject both attempts. This restriction of the
generator is distinct from the upper bound for the two-dimensional
`Family` comparison and from a mathematical requirement for resizing.

## Constructor data during bootstrap

`Derive Branches F.` works on an existing ordinary inductive outside a
section. The command preserves the original constructor, binders,
implicit arguments, elimination restrictions and universe declaration.
It uses the [checked telescope](../Infra/plugin/checked_constructor.ml)
to construct a record of the arguments of each constructor. Anonymous
arguments receive fresh names, starting with `arg1`. A nullary constructor
has an empty argument type with a single builder. The empty inductive has
no branches. The private free equality groupoid exposes data for its point
constructor. Its projections accept only that data. Case analysis on an
arbitrary point remains protected. The numeral wrappers use ordinary constructor lists. Their kernel
classification changes from variant to inductive.

In [BasicTypes](../Foundation/BasicTypes.v), `Sig` and `One` precede
completions that use them. The explicit `Derive Branches Deferred Fin.`
creates `Nat.Fin.next.Data` before equality exists. In
[Equality](../Foundation/Equality.v), `Resolve Branch Obligations.` runs
once transport is available. The new declarations belong to
`Equality.Fin.next`, which exports the earlier branch. The short name
`Fin.next.pack` is available after import. The original data keeps its
original path. The following example in [Branches.v](../Tests/HIT/Branches.v)
uses the index equality in the last slot.

```rocq
Definition packs (n : Nat) (i : Fin n) :
  Fin.next.pack (Nat.succ n) (n,(i,refl _)) = @Nat.next n i := refl _.
```

`Resolve Branches F.` resolves just one deferred family.
`Check Branch Obligations.` rejects any remaining deferred index helpers
in the loaded context. Use it at the end of a bootstrap stage. The
[registry](../Infra/plugin/branch_helpers.ml) records canonical constructor,
data and packer references. Both orders of importing distinct packers for
one constructor fail. Module aliases of an existing packer agree. A new
command cannot silently replace existing branch data.

The [interface comparison](../Tests/Integration/compare-ordinary.py) reads the
existing inductives and constructors from the two builds. Use the script from
the revised checkout with the environment for each installation in turn.
Run `python3 -B Tests/Integration/compare-ordinary.py --record BEFORE.json`
with the earlier installation, then use `--compare-before-language BEFORE.json`
with the new one. This checks the seven changes from variant to inductive,
the spelling `Type@{0}` in `SignedMagnitude`, and the move of `HProp`
in the attaching relation and its constructor. It compares all other
declarations, universe orders, constraints and argument modes exactly,
ignoring source positions. The migration covers 33 ordinary families and
88 constructors. Use `--compare BEFORE.json` for a strict comparison
between installations using the same language.

## One constructor layer

After equivalences are available, use `Derive Decomposition F as Layer.`
on a family with branch data. For instance, the
[decomposition client](../Tests/HIT/Decomposition.v) declares mutually
recursive trees and forests, derives branches for each, and then derives
both decompositions. A recursive argument is a tree or a forest of the
original family. Unpacking does not recursively unfold that argument.

For a family with index space $I$, fix its parameters. Each constructor
has a tag $k$, a telescope of arguments $a$ and a result index $r_k(a)$.
At $j:I$ its payload consists of those arguments followed by an actual
path $r_k(a)=j$. For several dependent indices the index is a point of
their total space. For a family without indices the payload is simply
the branch data. `Layer.D` pairs the tag with its payload.

- `unpack` observes a constructor and supplies reflexivity at its result index.
- `pack` uses the branch packer, transporting along the stored equality.
- `unit` reduces by constructor elimination. For `counit` the generator
  opens the dependent pairs and eliminates the final equality with fixed
  source. In the unindexed case it eliminates the branch record.
- `equiv` combines the two maps and both laws. `equality` applies `ua` in
  a common universe. It is the maps of the equivalence that compute on
  constructors by reflexivity.

The [generator](../Infra/plugin/constructor_decomposition.ml) accepts
ordinary families with unrestricted elimination and supported branch
telescopes. It rejects coinduction and the protected groupoid. The
public point-only command has an ordinary inductive underneath its
transparent wrapper. Its wrapper is checked before using the inductive.
No decomposition principle is supplied for a general higher inductive.
The client distinguishes the identity and swap witnesses while keeping
both constructor arguments fixed. Erasing the index path would identify
the two inputs.
