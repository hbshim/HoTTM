# HoTTM-native Trocq developer reference

HoTTM supplies paths, equivalences and univalence. The vendored Trocq backend uses them to prove how relations lift through type constructors. At a use of `trocq`, Elpi selects those proved constructions and assembles a Rocq term. For example, a full relation between two occurrences of `Type` is built by applying `Param44_Type44` to two named HoTTM-native proofs. The finished theorem can be inspected and kernel-checked like a handwritten theorem. For executable examples, see the [proof tutorial](trocq-tutorial.md).

## Source and build map

| Source directory | Responsibility | Where to start reading |
| --- | --- | --- |
| `Foundation/` | The cumulative foundation. The prefix through `Equivalence` provides native types, paths, homotopies, univalence and derived function extensionality. It registers the declarations used to build Trocq. The later `Logic` stage uses the installed backend. | [Equality](../Foundation/Equality.v), [Pointwise equality](../Foundation/PointwiseEquality.v), [Equivalence](../Foundation/Equivalence.v) |
| `vendor/trocq/std/` | The active mathematical backend. It gives the six directional records, proofs about their graphs, directional rules for functions and universes, and Rocq commands that generate combinations of those rules. | [Hierarchy](../vendor/trocq/std/Hierarchy.v), [function rules](../vendor/trocq/std/Param_forall.v), [universe rules](../vendor/trocq/std/Param_Type.v) |
| `vendor/trocq/generic/` | The public import, command/database declarations, relations for paths and datatypes, and Rocq entry points for Elpi's inductive derivations. Most compile as `Trocq.generic.*`. The inductive tools have a separate mapping, e.g. `Trocq.Relnm`. `std/generic/` links to these sources. | [Public exports](../vendor/trocq/generic/Trocq.v), [path rules](../vendor/trocq/generic/Param_paths.v), [derivation entry point](../vendor/trocq/generic/inductives/Relnm.v) |
| `vendor/trocq/elpi/` | Implementation of registration, class inference, rule selection and term construction. `generation/` assembles the Rocq hierarchy and generic rules. `inductives/` builds relations for particular datatypes. | [Class dependencies](../vendor/trocq/elpi/class.elpi), [translation](../vendor/trocq/elpi/param.elpi), [tactic](../vendor/trocq/elpi/tactic.elpi) |
| `Infra/TrocqBridge.v` | The production integration consists of `HoTTM.Infra.TrocqBridge`. It registers the witnesses, re-exports the graph/path interfaces and relates the graph of an equivalence to its univalence path. | [Bridge](../Infra/TrocqBridge.v) |
| `Tests/Trocq/` | HoTTM-specific regression fixtures in the logical namespace `HoTTM.Tests.Trocq`, three matrix runners, the kernel-check script and the compiled-universe inspector. Production modules import only the bridge. | [Native path test](../Tests/Trocq/NativePathTest.v), [dependency audit](../Tests/Trocq/EqualityAudit.v), [universe inspector](../Tests/Trocq/audit_contexts.py) |
| `vendor/trocq/tests/`, `examples/`, `docs/` inside the vendor tree | Backend unit/derivation tests and the stock-versus-local registry probe, optional standalone example developments, and upstream reference material. The source manifest and Makefiles determine what runs in `test-std`. | [Test manifest](../vendor/trocq/tests/_CoqProject.std), [examples manifest](../vendor/trocq/examples/std/_CoqProject), [backend source notes](../vendor/trocq/docs/codebase.md) |
| Parent `docs/` | The maintained reference and executable tutorial for this adaptation. Upstream provenance, authorship and license stay with the vendor source. | [Proof tutorial](trocq-tutorial.md), [modification notice](../vendor/trocq/MODIFICATIONS.md) |

The backend compiler imports [`HoTTM.Infra.TrocqPointwise`](../Infra/TrocqPointwise.v) with `-require-import`. Inside this adapter, `Homotopy` supplies Trocq’s historical names for the two inverse modules, their coercions, pointwise equality and evaluation. The module aliases and parsing abbreviations introduce no replacement proofs. The live build, isolated build and example compiler use the adapter privately. Ordinary imports leave `Homotopy` available for topology. The [path audit](../Tests/Trocq/EqualityAudit.v) checks the original inductive head at `HoTTM.Foundation.PointwiseEquality.PointwiseEquality.RightInverse.RightInverse`.

`TypeWitness.v` and `RelPaths.v` import HoTTM’s native scopes directly. The build passes `-noinit` to those two targets so the prelude cannot install competing equality interpretations. The other vendor files retain their prelude and Trocq notation.

The backend manifest names 40 Rocq sources. Following their `Extra Dependency` declarations and transitive Elpi `accumulate` directives reaches all 37 vendored Elpi source files. Some imports have important effects while exporting very little Rocq mathematics. `Trocq.generic.Database` declares the shared database, `Trocq.Relnm` attaches the polymorphic lookup and derivation hooks, and the public Trocq import registers `Param10_paths` and `Param01_paths`. Other modules are opt-in. For example, `Trocq.Param_Prop` generates directional rules for `Prop` and the equality audit explicitly loads it. [Build manifest](../vendor/trocq/std/_CoqProject) · [Database](../vendor/trocq/generic/Database.v) · [Derivation hooks](../vendor/trocq/generic/inductives/Relnm.v) · [Prop rules](../vendor/trocq/std/Param_Prop.v)

Each arrow below points from a prerequisite to a consumer. The Elpi sources participate both when compiling Trocq and when running a tactic in a user's proof.

```mermaid
flowchart TD
    C["Bootstrap prefix through HoTTM.Foundation.Equivalence"]
    E["Vendored Elpi generation and registration code"]
    H["Trocq.Stdlib, Hierarchy and Param_lemmas"]
    G["Trocq.Common: graphs of maps and equivalences"]
    F["Param_arrow and Param_forall"]
    W["TypeWitness: eq_relation and directional universe rules"]
    R["RelPaths: relation_path and its inverse laws"]
    T["Param_Type and Param: generated rules and tactic"]
    P["Public Trocq import and datatype rules"]
    B["HoTTM.Infra.TrocqBridge: registrations"]
    U["Cumulative HoTTM.Foundation and subject libraries"]
    C --> H
    E --> H
    H --> G
    H --> F
    H --> W
    H --> R
    W --> R
    F --> T
    W --> T
    E --> T
    T --> P
    G --> P
    P --> B
    R --> B
    B --> U
```

Use the standard development shell and run `make -j8 all integration` for the mathematical library or `make -j8 check-isolated` for the backend fixtures. [Build instructions](build-portability.md)

1. The bootstrap target compiles the cumulative prefix through `_build-local/default/Foundation/Equivalence.vo`. On a fresh build Dune can resolve the Trocq theory name against a source-only view of the vendor tree while it scans dependencies. The prefix includes the Ltac2 tactics, the product command and numeral infrastructure. The compiled prefix participates in the backend cache key. [Build rules](../Makefile) · [Dune theory](../dune)
2. `make trocq` checks those foundation objects and the installed backend. When a rebuild is needed it stages the working vendor sources, runs the vendor Makefile's `std` installation and installs it under `.trocq-dev` in the checkout’s machine-local cache. The `.v` sources import the core directly. The build keeps universe polymorphism and uses the pinned toolchain without Coq-HoTT or `-indices-matter`. At this stage the generic strong rules can already be type-checked with explicit arguments for the mathematical witnesses. [Artifact compatibility](build-portability.md) · [Vendor build](../vendor/trocq/Makefile) · [Source and load-path manifest](../vendor/trocq/std/_CoqProject)
3. `make foundations` builds the public `HoTTM.Foundation` with the installed backend. `make` or `make all` builds the full live HoTTM development. `make integration` checks the cumulative import, graph eliminators and the executable transfer guide. [Root theory](../dune) · [Live export checks](../Tests/Integration/Exports.v)
4. `make check-isolated` (also `make check`) stages only the canonical core, vendored backend and tests, bridge, and test-owned fixtures. It repeats the foundation build and backend installation in a fresh workspace, then builds the Dune alias `@Tests/Trocq/default` there. The source list excludes live mathematical modules before Dune dependency analysis. The tests use the same compiled foundation prefix as their private backend. [Build script](../Tests/Trocq/check-isolated.sh) · [Frozen example](../Tests/Trocq/Frozen/DeMorgan.v)

## The mathematical contracts

The tables use module prefixes from the compiled libraries. In the foundation table, for example, `Equality.eq` abbreviates `HoTTM.Foundation.Equality.eq`. All path equations below use this inductive equality. The public Trocq import exports its notation for `=`. The backend uses Ltac2 and Elpi. It also supplies relations on Rocq’s `list`, `nat` and other datatypes for clients that use those constructor heads. Those datatype relations express their graph laws with HoTTM paths. [Notation binding](../vendor/trocq/std/HoTTNotations.v) · [Native equality audit](../Tests/Trocq/EqualityAudit.v)

### The mathematical backend

The bootstrap ends at `Foundation.Equivalence`. Quivers, fibres, groupoid equality algebra and equivalences are available there. For a map `f : A → B`, the relation `HoTTM.Foundation.Quiver.function_relation f x y` is the equality `f x = y`. The map and equivalence registrations use this relation directly. At fixed endpoints `RelatedPair.pred (function_relation f) x y` reduces to the same equality. The total space `FunctionGraph f` additionally stores both endpoints. Fixing only the target gives the ordinary fibre and its existing contraction for an equivalence. The backend also uses converse, witness-retaining relational composition, action on equality with changed endpoints, and contractibility of the fibres of an equivalence. The truncated composition in later relational mathematics has a different universal property. It is formed by truncating precisely that witness type. The public Trocq relation strengths and the selection of translation rules are unchanged. [Relations](../Foundation/Quiver.v) · [Trocq graph](../vendor/trocq/std/Common.v) · [Composition](../vendor/trocq/generic/Param_trans.v) · [Fibres of equivalences](../vendor/trocq/std/RelPaths.v)

The backend exports rules for HoTTM’s `Zero`, `One`, `Two`, naturals, sums, products, lists, and options. The two option registries are exercised in separate scopes. Ordinary mathematics uses `option` from `RocqNumberBridge`. The interoperability fixture independently derives rules for `Corelib.Init.Datatypes.option`. [Kernel dependency audit](external-dependencies.md)

### Substitution and relational transfer

`rewrite` uses the motive selected in the goal or hypothesis. For a transparent equality `ua e`, an element, a constant-domain or constant-codomain function, or an endomorphism has an explicit computational action. The arrow cases use Trocq’s existing covariant and contravariant maps. The criteria `substitution_realization` and `inverse_substitution_realization` prove agreement with transport by equality induction and the counit of univalence. An arbitrary motive retains its ordinary transport. The traversals serve different purposes. Rocq selects occurrences in a term for substitution. Elpi translates a judgement under a relation and registrations. [Bridge](../Infra/TrocqBridge.v) · [Checked computation laws](../Tests/Integration/SyntheticRewrite.v)

A printed universe instance can distinguish two occurrences that compute to the same term. In HoTTM natural addition, consider the following two left endpoints, with `Set < i < j < t`.

```coq
Nat.add@{b c} (Nat.add@{a b} x y) z
Nat.add@{i j} (Nat.add@{t t} x y) z
```

Rocq 9.1.1's `pattern` matches these constant heads structurally. The outer addition requests `b = i` and `c = j`. The inner one requests `a = t` and `b = t`. Together they require `i = t`. Checking the two terms by kernel conversion succeeds in the existing universe graph. The natural-number universe has irrelevant variance. Reduction of the open additions suffices even when all six levels are rigid. [Rocq occurrence matching](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/find_subterm.ml#L130-L147) · [Rocq pattern abstraction](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/tacred.ml#L1357-L1380)

The occurrence traversal first tries Rocq’s structural test. This instantiates flexible lemma parameters directly and keeps ordinary rewrites over large transparent proofs fast. If the structural test rejects a node with the same term shape, the matcher asks Rocq for conversion in the current universe graph and then for conversion with inferred constraints if necessary. Rocq still numbers occurrences, checks the dependent motive, and applies the original equality proof. Trocq receives that same motive for computational substitution. [Matcher](../Infra/plugin/hottm_rewrite.ml) · [Substitution tactic](../Infra/Tactics/rewrite.v) · [Dependent and mixed-instance regressions](../Tests/Integration/SyntheticRewrite.v)


In the arithmetic experiment `residue_eq_fin m nz` identifies the residue carrier with the finite index type. Rewriting a squaring function transports it to those indices by conjugation. The map from integers onto residues instead supports a split-surjection transfer. In topology a homeomorphism identifies the types of open sets using continuity in both directions. [Arithmetic](../FermatLittleTheorem.v) · [Applications](../Tests/Integration/ModularTransfer.v) · [Topology](../Mathematics/Topology/Homeomorphisms.v)

### From paths to equivalences

| Under `HoTTM.Foundation` | Mathematical use and consumers | What an interface change affects |
| --- | --- | --- |
| `Sig`, `Sig.pair`, `Sig.pr1`, `Sig.pr2` | Dependent pairs used for fibers, relation constructions, and the witnessed composites used by Trocq. `exists` exposes the constructor with the arguments expected by the derivation code. [BasicTypes](../Foundation/BasicTypes.v) | A representation or argument-order change reaches projections, pattern matches and the `trocq.exist` registration. |
| `Equality.eq`, `refl`, `eq_dom_rect`, `transport`, `ap`, `Eq.concat`, `Eq.inv` | Native paths, induction with one endpoint fixed, dependent transport and path algebra. Used from the graph fields through to universe rules. Rocq keys include `trocq.paths`, `trocq.paths_ind` and `trocq.ap`. [Equality](../Foundation/Equality.v) | Constructors, endpoints, motive shape and computation at reflexivity matter. Generated discrimination proofs apply `ap` to the native two-element constructor classifier and eliminate the resulting impossible equality. [Constructor discrimination](../vendor/trocq/elpi/inductives/mR.elpi) |
| `PointwiseEquality.happly`, `Equivalence.funext`, `Equivalence.funext_equiv`, `Equivalence.happly_funext`, `Equivalence.funext_happly` | Evaluation sends a function path to pointwise paths. The forward map of `funext_equiv f g` extends a homotopy. Beta says `happly (funext_equiv f g h) = h`, and eta says `funext_equiv f g (happly p) = p`. The bridge registers the internal extension function and beta. For `trocq_path (funext f g)`, it uses the supplied equivalence in either direction. Eta is available to ordinary HoTTM proofs. [Pointwise equality](../Foundation/PointwiseEquality.v) · [Equivalence](../Foundation/Equivalence.v) | The signature of extension and the orientation of beta are checked by the backend. A change to eta alone does not change this registration contract. |
| `Equiv`, `Equiv.map`, `Equiv.inverse`, `Equiv.unit`, `Equiv.counit`, `Equiv.right_coherence` | For maps `f,g`, the laws are `x = g (f x)`, `f (g y) = y` and `ap f (unit x) = (counit (f x))⁻¹%_eq`. The constructive graph of an equivalence uses that last law for its reverse Map4 section. [Equivalence](../Foundation/Equivalence.v) · [Quiver proof](../vendor/trocq/std/Common.v) | Changing fields or orientations affects the graph proof and construction of equivalences from relations. Clients projecting the maps can rely on their computation. |
| `Equivalence.idtoequiv`, `ua`, `ua_unit`, `ua_counit`, `ua_right_coherence`, `univalence_equiv` | Path induction gives the forward map `(A = B) → (A ≃ B)`. HoTTM supplies its inverse and coherence as foundation axioms. `univalence_equiv` packages them. They underlie derived extensionality and the relation-to-path construction. [Equivalence](../Foundation/Equivalence.v) | Changes to these laws reach the mathematical proofs in `RelPaths`. The tactic only needs the resulting checked relation-path interface. |

### Directional information in a relation

Fix `R : A → B → Type` and write `graph f a b` for `f a = b`. In the following table, `in` denotes `map_in_R` and `out` denotes `R_in_map`. Each row describes the actual fields of `Trocq.Hierarchy.MapN.Has R`. [Record definitions](../vendor/trocq/std/Hierarchy.v)

| N | Contents |
| --- | --- |
| 0 | Empty record. The surrounding relation still supplies the family `R`. |
| 1 | A map `f : A → B`. |
| 2a | `f` and `in : ∀ a b, graph f a b → R a b`. |
| 2b | `f` and `out : ∀ a b, R a b → graph f a b`. |
| 3 | `f` and both conversions. |
| 4 | All Map3 fields and `R_in_mapK : ∀ a b r, in a b (out a b r) = r`. |

`Trocq.Param_lemmas.RmmRK` proves the other composite, `out a b (in a b p) = p`, by based path induction and path cancellation. This matters because the graph conversions really give an equivalence at level 4, including for higher paths. Level 3 supplies the conversions alone. The weakening order is `4 → 3 → {2a, 2b} → 1 → 0`. The two middle branches are incomparable. [Opposite composite](../vendor/trocq/std/Param_lemmas.v) · [Class order](../vendor/trocq/elpi/class.elpi)

`Trocq.Hierarchy.ParamMN.Rel A B` is a generated record with fields `R`, `covariant : MapM.Has R` and `contravariant : MapN.Has (sym_rel R)`, where `sym_rel R b a := R a b`. The digits are independent. For example `Param01.Rel A B` gives `comap : B → A`. The coercions forget fields so the same projections `Trocq.Hierarchy.map`, `comap`, `map_in_R`, `R_in_map` and their reverse versions work on stronger records. `Param44` is the module for the strongest of the 36 pairs. Its `Rel` is the full record and `Param44.R A B r` is the family inside it. The constructor and projection shapes are inputs to Elpi generation and user registrations. A representation change needs coordinated edits to both. [Hierarchy](../vendor/trocq/std/Hierarchy.v) · [Record generator](../vendor/trocq/elpi/generation/hierarchy.elpi)

### The full relation and native equality

| Qualified declaration | Construction and downstream use | Change-sensitive properties |
| --- | --- | --- |
| `Trocq.Hierarchy.id_Param44`, `Trocq.Common.equiv_to_param` | The identity relation uses native equality itself. An `e : A ≃ B` gives the full graph `λ a b ↦ e a = b` constructively. Ordinary transfers can register that graph immediately. [Hierarchy](../vendor/trocq/std/Hierarchy.v) · [Common](../vendor/trocq/std/Common.v) | The identity family at reflexivity and the graph's computational behavior feed later decoding and graph lemmas. |
| `Trocq.TypeWitness.eq_relation` | For `p : A = B`, transport `id_Param44 A` in `λ Y ↦ Param44.Rel A Y`. This is the decoder in the sort rules and the inverse map of the final equivalence. [TypeWitness](../vendor/trocq/std/TypeWitness.v) | Computation at `refl` and the direction of transport matter. The registration type names this decoder. |
| `Trocq.RelPaths.relation_equivalence`, `relation_path` | Extract `map r` and `comap r` and prove the two inverse homotopies from the graph fields. Package the maps and their laws in a `QuasiInvertibleMap`. HoTTM’s `quasi_invertible_map_to_equiv` supplies the triangle law. Then `relation_path r := ua (relation_equivalence r)`. Strong sort rules consume the encoder. [RelPaths](../vendor/trocq/std/RelPaths.v) | Its type, universes and compatibility with the chosen decoder are essential. It is possible to replace the proof of an inverse law while preserving these contracts. |
| `Trocq.RelPaths.relation_path_section`, `path_relation_section` | The first proves `relation_path (eq_relation p) = p` using path induction and `ua_unit`. The second proves `eq_relation (relation_path r) = r`. It uses `path_relation_graph`, `ua_counit`, equivalence of graph fibers and `param44_ext`. The latter upgrades equality of families to equality of records using `map4_unique` for a fixed family. [RelPaths](../vendor/trocq/std/RelPaths.v) | Map4 at `Type` consumes the **second** equation. Registering the first in its place is a type error. The proofs of the internal uniqueness lemmas can be reorganized. |
| `Trocq.RelPaths.relation_path_equiv` | Packages both maps and both composites as `Param44.Rel A B ≃ (A = B)`. Adjointification provides the triangle. `HoTTM.Infra.TrocqBridge.equiv_to_param_path` identifies the path of an equivalence graph with `ua e`. [RelPaths](../vendor/trocq/std/RelPaths.v) · [Bridge](../Infra/TrocqBridge.v) | This is a user-facing equivalence. Its forward and inverse projections compute to the encoder and decoder. A change to this packaged interface reaches clients and the projection tests. The generator consumes the smaller encoder/section pair. [Projection tests](../Tests/Trocq/UniverseTest.v) |

### Which evidence a generated rule takes

The directional source relations are `Trocq.Param_arrow.R_arrow` and `Trocq.Param_forall.R_forall`. For sections `f,f'` the latter asks, for each related `a,a'` and witness `r`, for a fiber witness relating `f a` and `f' a'`. The arrow is the constant-codomain case with its own rules. The following table describes **extra proof arguments** to the compiled constructors. The input relations and their required classes still have to be supplied. Use the strongest applicable row if either direction requires it. [Arrow proofs](../vendor/trocq/std/Param_arrow.v) · [Dependent-product proofs](../vendor/trocq/std/Param_forall.v) · [Sort proofs](../vendor/trocq/std/TypeWitness.v)

| Direction required | Arrow or dependent product | `Type` |
| --- | --- | --- |
| Only 0, 1, 2a | No extensionality argument. | Weak dispatcher `Trocq.Param.PParamMN_Type` takes the two inner class tags. |
| 2b or 3, neither side 4 | `Trocq.Param_arrow.ParamMN_arrow_ext` or `Trocq.Param_forall.ParamMN_forall_ext` takes extension at the result fibers. Map3 also builds the equality-to-relation direction. | `Trocq.Param_Type.ParamMN_Type44` takes the encoder. The inner relation is `Param44.Rel`. Map3 uses `eq_relation` to decode. |
| 4 | The same constructor family takes inner extension, outer extension and beta for the inner extension. `Map4_forall_ext` applies extension under the related indices and uses `happly` on beta to prove its section. | The same constructor family also takes the section for the encoder. The reverse directional rule uses path inversion and its involution. |

`MN` in these names stands for concrete digits, e.g. `Trocq.Param_forall.Param44_forall_ext`. The class dependency functions `dep-arrow` and `dep-pi` calculate the domain and codomain requirements and combine them with the reversed requirements for the other direction. For an output `01`, an arrow needs domain `10` and codomain `01`. A dependent product needs domain `2a0` and fibers `01`, since it must also construct evidence relating the indices. For output `2b0` both need `02a` and `2b0`. Changing these tables independently of the Rocq proofs can make generated applications ill-typed. [Dependencies](../vendor/trocq/elpi/class.elpi) · [Arrow generator](../vendor/trocq/elpi/generation/param-arrow.elpi) · [Product generator](../vendor/trocq/elpi/generation/param-forall.elpi)

## A registration's path to the kernel

1. **Compile the generic rule.** Elpi combines the two directional records into a Rocq declaration. For example, `Param44_forall_ext` abstracts over `Trocq.Stdlib.funext_rule@{i j k}`, a second `funext_rule@{i k k}` and `funext_beta_rule@{i j k} ext`. A strong sort rule abstracts over `Trocq.TypeWitness.relation_type_eq@{i j}` and, for 4, `relation_transport_section@{i j} code`. For function rules, `i` is the domain level, `j` is the fiber level and `k` accommodates the function path, with `i,j ≤ k`. For the sort rule, `i < j` allows small types to occur as endpoints of a path in their universe. Rocq type-checks each generated declaration. [Function signatures](../vendor/trocq/std/Stdlib.v) · [Proof argument selection](../vendor/trocq/elpi/generation/funext.elpi) · [Sort generator](../vendor/trocq/elpi/generation/param-type.elpi)
2. **Register native witnesses in the bridge.** `Trocq Register Funext Equivalence.eq_of_pt_eq happly_funext.` checks beta against that particular extension. `Trocq Register RelationPaths relation_path path_relation_section.` checks the decoder section against that particular encoder and explicitly checks both declarations are polymorphic. `trocq.db` retains the declaration references. A request for a strong rule with missing evidence produces a registration error. The separate command `Trocq Use r.` indexes the related heads and input/output classes in the type of `r` and adds available weakenings. [Bridge](../Infra/TrocqBridge.v) · [Registration](../vendor/trocq/elpi/vernac.elpi) · [Database](../vendor/trocq/elpi/database.elpi)
3. **Translate a goal.** For goal `G` the tactic requests `Param01.Rel G G'`. It annotates subterms, translates constants via registered witnesses and binders via related variables, and solves the resulting class constraints. `data.elpi` calls `coq.env.global` on a stored reference where a term is needed. For a polymorphic declaration the result is a reference with a fresh universe instance (`pglobal`). Thus the two uses of the registered extension function can have different instances while beta is constrained to the inner use. A full sort occurrence becomes `Param44_Type44 (@relation_path) (@path_relation_section)`. Rocq checks constraints from the applications. [Translator](../vendor/trocq/elpi/param.elpi) · [Witness lookups](../vendor/trocq/elpi/data.elpi)
4. **Finish the proof.** The tactic refines with `@comap G G' r (_ : G')`, elaborates it and checks its type against the original goal. Filling the hole gives an ordinary Rocq term. Naming a different proof for a field can leave term construction intact while changing the term's transitive assumptions. [Tactic](../vendor/trocq/elpi/tactic.elpi)

For a new inductive, `#[only(trocq_poly)] Elpi derive I.` has its own registration phase. It obtains the binary relation and its constructor witnesses, then derives directional structures, symmetries and the 36 full records through `I_rel44`. The binary registry can reuse named polymorphic inductives and constructors. Ordinary polymorphic inputs use the stock binary translator. The local template branch asks Rocq for the sorts of an *applied* head and for constructor types at those parameters, so a template default need not enter the generated relation. That branch handles non-record, unindexed inputs with uniform type parameters. A parameter still fixed at a global carrier after elaboration is a genuine restriction. Existing binary registrations, as for `prod_R` and `pair_R`, are a separate route. Full automatic map derivation also requires uniform parameters and its map-building pass rejects indexed arities. Indexed datatypes can have hand-proved lifting rules, as the vector module illustrates. [Map builder](../vendor/trocq/elpi/inductives/mymap.elpi) · [Vector rules](../vendor/trocq/generic/Param_vector.v) [Derivation entry](../vendor/trocq/generic/inductives/Relnm.v) · [Template handling](../vendor/trocq/elpi/inductives/polymorphic.elpi) · [Product registration](../vendor/trocq/generic/Param_prod.v)

## What to check after an edit

- **Statement and computation.** An internal theorem used solely by application can normally receive a different proof of the same type. Recheck the universe context and transitive assumptions. For transparent data and maps, definitional equalities also matter. The two projections of `relation_path_equiv` are tested by `refl`. Changing transparency, the identity graph, or the behavior at reflexivity can break clients even with identical printed types. Field order, registration keys and callable argument order are implementation choices with concrete consumers. [Projection tests](../Tests/Trocq/UniverseTest.v) · [Registration code](../vendor/trocq/elpi/vernac.elpi)
- **Selected term and assumptions.** `Elpi audit_paths` checks transitive references for Corelib equality and can require named constants to occur directly in a completed declaration. `Print Assumptions` answers a different question. In this checkout `equiv_to_param` and `eq_relation` are closed, `relation_path` uses `ua`, and the completed full-sort transfer uses `ua` and `ua_counit`. The packaged `relation_path_equiv` also uses `ua_unit`. The foundation's fourth axiom, `ua_right_coherence`, is a field of `univalence_equiv`. The dependency closure depends on which construction the proof actually used. [Assumption expectations](../Tests/Trocq/check-univalence.py) · [Equality audit](../Tests/Trocq/EqualityAudit.v)
- **Universes.** `Set Printing Universes.` followed by `About` shows the generalized parameters and constraints. For the kernel-level audit, `make check` writes `*-contexts.tsv` and `*-constraints.tsv.gz` in the run directory it prints under `_build-trocq/`. The latter lists both endpoints of every constraint. A bound between generalized parameters differs from a bound involving a fixed global level. The high-universe controls deliberately put the old Corelib equality ceiling *below* a test parameter. This concerns instantiation, independently of which axioms appear in a proof. The recursive fixture's `Tree_rel44` has 5,803 generalized levels and 6,356 constraints on the pin. Its completed transfer has 76 levels and 30 constraints. This affects derivation cost. [Universe inspector](../Tests/Trocq/audit_contexts.py) · [Inductive fixture](../vendor/trocq/tests/inductives/polymorphic.v)
- **Coverage.** `make check` runs vendor `test-std`, 27 strong arrow and 27 strong dependent-product cases, all 36 sort cases, and 36 inductive classes on each of ten datatypes. The fixtures exercise native equality and De Morgan, nested universes, dependent sections, recursive transfer and independent instances. The scripts also recheck compiled objects with `rocq check`. [Function matrix](../Tests/Trocq/check-funext.py) · [Universe matrix](../Tests/Trocq/check-univalence.py) · [Inductive matrix](../Tests/Trocq/check-inductives.py)
