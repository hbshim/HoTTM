# Code Base

This page is a list of useful documentation regarding how is constructed the code behind Trocq.
The intended audience is people who will help develop Trocq, or those who want to understand its code.

## Rocq

HoTTM builds the backend in `std/` and the shared relation and inductive
machinery in `generic/`. The original HoTT implementation is available in
the upstream Git revision recorded in the [modification notice](../MODIFICATIONS.md).

### Paths in the backend

The public `Trocq` entry point and all `Map*.Has` records use
`HoTTM.Foundation.Equality.eq`. The identity relation is this inductive
family itself. The scope in `std/HoTTNotations.v` gives the existing
short path and pair notations their HoTTM meanings. Each notation points at
a foundation declaration.

| Construction | Implementation |
| --- | --- |
| Path induction, transport, action of a function on a path | `Equality.eq_dom_rect`, `transport`, `ap` |
| Inversion, concatenation, cancellation and involution | `Equality.Eq` |
| Pointwise paths and evaluation | `Homotopy.homotopy` and `happly` |
| Pairs, relation composition and split maps | `BasicTypes.Sig.Sig`, `HoTTM.Foundation.Quiver.relation_composite`, `Homotopy.LeftInverse.LeftInverse` and `RightInverse` |
| Graph of an equivalence | `Common.equiv_to_param` uses `Equiv.inverse`, `Equiv.unit`, `Equiv.counit` and `Equiv.right_coherence` |
| Equality of full relation records | `RelPaths.param44_ext` uses native sigma paths, contractibility of equivalence fibres and the forward map of `funext_equiv` |

The comparison `A <->> B` used to reverse a function relation is a
retraction `Σ (g : B → A), Homotopy.RightInverse.RightInverse g`. Its section `f`
comes with precisely the law `g (f a) = a`. `flip_arguments` satisfies this contract
by exchanging two arguments. In `Param_lemmas.v`, `RmmRK` proves the other
graph inverse law for Map4. For a fixed input, its composite on paths sends
`p` to `l · p` by based induction. The given Map4 section yields `l · l = l`.
Right cancellation gives `l = refl`. This proof applies to higher paths too.

### Function and universe rules

A generic function constructor accepts `funext_rule@{i j k}`. Its pointwise
paths are in `j` and its function path is in `k`, with `i, j ≤ k`.
Map4 additionally takes extensionality for the outer family and the native
evaluation law. The bridge registers the internal forward function of `funext_equiv` and its evaluation law `happly_funext`.
The two calls in a strong rule instantiate the former declaration independently.
Trocq discriminates distinct constructors by mapping them into HoTTM’s
two-element type and eliminating the resulting impossible equality. The Elpi
dispatcher, constructor projection and binary registration still use Rocq-Elpi’s
derivation API. [Dependency inventory](../../../docs/external-dependencies.md)

The arrow and dependent-product generators instantiate each directional
constructor with `coq.env.global`, then generalize the universes of the
checked application. Based induction may need a fresh universe strictly
above its motive. For a small universe `i`, the compiled
`relation_type_eq@{i j}` and `relation_transport_section@{i j}` have just `i < j`.
`Map4.Has@{i}` and `id_Param44@{i}` have no constraints on `i`.
The proof of `relation_path_equiv@{i j u}` uses a further fresh level
with `j < u`.
Corelib's `eq_sym` and `eq_trans` use the global
`Logic_lemmas.equality.u0`. The native rules can be instantiated strictly
above it, as checked by `UniverseTest.above_core_equality`.

A full relation supplies a map, an inverse and both homotopies. HoTTM packages these data in `QuasiInvertibleMap` and
adjointifies them and `ua` gives `relation_path`. In the other direction,
`eq_relation` transports the identity relation along a native path.
`relation_path_section` follows by path induction and `ua_unit`. The other
section is more substantial. For a fixed relation, the first two Map4 fields
are determined by the centers of its rows. The remaining fields choose points
in fibres of equivalences, using Trocq's proved converse section `RmmRK`.
These fibres are contractible. Thus two Map4 structures on the same family
are equal. Pointwise univalence identifies the transported identity graph
with the given family, and uniqueness identifies both structure fields.

`std/TypeWitness.v` packages the directional Map rules. Map2b uses the
native relation path. Map3 also decodes a path by transport. Map4 additionally
uses the proved section `eq_relation (code A B r) = r`. The reverse rule
inverts the native path and uses path involution in its section proof.

At backend compilation, `elpi/generation/param-type.elpi` assembles each
`ParamMN_Type44` from its forward and reverse maps. A rule takes `code`
and takes `section` exactly when either direction is 4. Rocq checks the
assembled term and generalizes its universe context. During registration,
`vernac.elpi` checks the section against the supplied path theorem.
`database.elpi` stores their declaration names. During translation,
`data.elpi` obtains a fresh instance of each required declaration with
`coq.env.global`. For example, a full sort translation constructs
`Param44_Type44 (@relation_path) (@path_relation_section)`.
The weak dispatcher takes only the two inner class tags. `param.elpi`
checks source and target sort convertibility, including when separately
written occurrences of `Type` have fresh universe variables.

### Kernel and metaprogramming dependencies

The sort `Prop` belongs to Rocq’s kernel. The proof and tactic language, Elpi
registries, and generated native proof terms have different dependencies.
The published Trocq mathematical relations use HoTTM datatypes throughout.
Corelib inputs are supplied explicitly by the separate interoperability
fixture. The ordinary backend has no Corelib datatype registration. The
kernel audit follows constants through definitions, opaque proofs and
generated declarations. [Audit and inventory](../../../docs/external-dependencies.md)

The stock Rocq-Elpi 3.4.0 binary registry constructs a `global` for a
registered inductive such as `prod_R`. The local registry clauses in
`Relnm.v` use the actual declaration reference and request an independent
universe instance on lookup. The ordinary `derive.param2` translator
continues to handle universe-polymorphic input inductives.

For template inductives the stored arity and constructor signatures contain
their default levels. `trocq.parameter-sorts` elaborates `I _ ... _` and reads
the types of those arguments. `trocq.template-decl` binds `A`, `A'` and
their relation at the inferred sorts. It obtains the types of the inductive
and constructor applications from Rocq in that context and calls the existing
`param` translator on those types. Recursive applications resolve to the
relation currently under declaration. Rocq checks the inductive block before
`derive.param2.main_register` registers its head and each constructor. Tags
use the same applied arity. The guard accepts non-record datatypes with
uniform type parameters and no indices. A fixed parameter in a mixed template
keeps its original bound. [Rocq's template metadata](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/declarations.mli#L18-L43)

The function, universe, equality and inductive rules instantiate polymorphic declarations independently. Eleven standalone examples use Ltac2 with the pinned backend. The four original Mathematical Components examples remain separate upstream references. The integration suite checks the corresponding HoTTM mathematical applications. [Case studies](quick-start.md)

## Elpi

[Elpi](https://github.com/LPCIC/elpi/tree/master) is a logic programming language which is extensively used in Trocq.
Using a [Rocq-Elpi API](https://github.com/LPCIC/coq-elpi), we are able to manipulate Rocq terms and apply our inferences rules to it.
All elpi code from this project is in `elpi/` subfolder.

### Guidelines
When contributing to elpi code, you have to follow the following rules:
- Never have a term of type term `pglobal G _` or `global G` if G is an uvar as Rocq is unable to print them
- Never have a term of type param-class `pc M N` if M or N is an uvar.
  It allows much shorter code where we only have to check U = uvar, rather than
  U = uvar | U = pc uvar _ | U = pc _ uvar | U = pc uvar uvar.
- Predicates `sub-type`,`eq`,`classes` should only be called on aterms that are types, i.e. aterms whose forgotten term has type some sort.
  This allows to remove edge cases that are not well defined (for exemple, such a term cannot be λx:_,_).
  There is still some code used internally by those functions (i.e. recursive calls), but this should be removed.
- Logging prints should start with a tag '[f]' where f is the calling predicate.
- No call to `coq.error`, one should always use `trocq.error` which is defined in `util-rocq.elpi`.
- An elpi file should accumulate all of its dependencies using `accumulate` predicate.
  If you add a new file, don't forget to add it to the graph below (`elpi-dependencies.dot` file) and
  to regenerate the `elpi-dependencies.svg` file with command `dot -Tsvg docs/elpi-dependencies.dot > docs/elpi-dependencies.svg`.

### Dependency graph

Below is a dependency graph of all elpi files.

A full arrow A ---> B means "A is a dependency of B" or "B depends on A" and therefore, file A accumulates file B.

A square box means that the file should be available at syntherp phase (less access to coq-elpi's API)

`constraints` cluster contains files in the constraints subfolder.
Technically, only `constraints.elpi` is needed for typing, but the other files contain executive content of the constraints graph.

![Dependency diagram of all elpi files](./elpi-dependencies.svg "Elpi Dependencies")


## Website

The vendored documentation uses Docsify. To preview it from the repository root, serve the sources with `python3 -m http.server` inside the development shell and open `/vendor/trocq/docs/` on the local server. This also makes the links to the HoTTM source and guides available.
