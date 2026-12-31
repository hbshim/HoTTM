# HoTTM-native Trocq developer reference

The [native build and implementation guide](native-trocq.md) describes the maintained
OCaml translator and its tests. [The tutorial](trocq-tutorial.md) uses the current
declaration and proof commands.

## Source and build map

| Source | Responsibility |
| --- | --- |
| [Foundation](../Foundation/Dependencies.md) | The prefix through [Equivalence](../Foundation/Equivalence.v) supplies native types, paths, homotopies, univalence and derived function extensionality. |
| [Transfer theory](../Infra/Transfer/README.md) | Six directional structures and proofs about their graphs, function and universe rules, datatype relations and the [public import](../Infra/Transfer/Trocq.v). |
| [Source generator](../tools/native-transfer.py) | Run the [OCaml generator](../Infra/plugin/trocq_generate.ml) over the [class order](../Infra/plugin/trocq_class.ml), fill six templates and assemble 27 Gallina modules in a private tree. |
| [Commands](../Infra/plugin/trocq_native_command.mlg) and [Ltac2](../Infra/Transfer/TrocqLtac2.v) | Expose [registration](../Infra/plugin/trocq_registry.ml), [inductive derivation](../Infra/plugin/trocq_inductive.ml), [rule selection](../Infra/plugin/trocq_rules.ml) and [translation](../Infra/plugin/trocq_translate.ml). |
| [Bridge](../Infra/TrocqBridge.v) | Register the witnesses, re-export the graph and path interfaces and identify the path of an equivalence graph with its univalence path. |
| [Native tests](../Tests/Trocq/native_build.py) | Compile generated and handwritten clients, check native isolation and inspect [compiled universe contexts](../Tests/Trocq/audit_contexts.py). |

The backend compiler imports [`HoTTM.Infra.TrocqPointwise`](../Infra/TrocqPointwise.v) with `-require-import`. Inside this adapter, `Homotopy` supplies Trocq’s historical names for the two inverse modules, their coercions, pointwise equality and evaluation. The module aliases and parsing abbreviations introduce no replacement proofs. The live build, isolated build and example compiler use the adapter privately. Ordinary imports leave `Homotopy` available for topology. The [path audit](../Tests/Trocq/EqualityAudit.v) checks the original inductive head at `HoTTM.Foundation.PointwiseEquality.PointwiseEquality.RightInverse.RightInverse`.

The compiler uses `-boot -noinit` and explicit load paths. The [Ltac2 interface](../Infra/Transfer/TrocqLtac2.v) loads `HoTTM.ua` and `HoTTM.transfer`. The public import re-exports [Relnm](../Infra/Transfer/Relnm.v) and registers `Param10_paths` and `Param01_paths`. [Proposition rules](../Infra/Transfer/Param_Prop.v.in) are loaded explicitly in the [equality audit](../Tests/Trocq/EqualityAudit.v).

Each arrow points from a prerequisite to a consumer.

```mermaid
flowchart TD
    C["Bootstrap prefix through HoTTM.Foundation.Equivalence"]
    E["Native class order and rule generator"]
    H["Trocq.Stdlib, Hierarchy and Param_lemmas"]
    G["Trocq.Common: graphs of maps and equivalences"]
    F["Param_arrow and Param_forall"]
    W["TypeWitness: eq_relation and directional universe rules"]
    R["RelPaths: relation_path and its inverse laws"]
    T["Param_Type and Param: generated rules and dispatch"]
    N["Native plugins and Ltac2 interface"]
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
    T --> N
    N --> P
    G --> P
    P --> B
    R --> B
    B --> U
```

Use the standard development shell and run `make -j8 all integration` for the mathematical library or `make -j8 check-isolated` for the backend fixtures. [Build instructions](build-portability.md)

1. The [build guard](../tools/live-build.py) prepares Ltac2 and the native plugins. It builds the prefix through `Equivalence` and `TrocqPointwise` with an empty transfer directory on the load path.
2. `make trocq` compiles the transfer theory against those same objects and verifies the installation under `.trocq-dev` in the checkout’s machine-local cache. The compiled prefix participates in the cache key. [Build rules](../Makefile) · [Dune theory](../dune)
3. `make foundations` builds the public `HoTTM.Foundation`. `make all` builds the full development. `make integration` checks cumulative imports, graph eliminators and the executable transfer guide.
4. `make check-isolated` (also `make check`) runs the [source-only build](../Tests/Trocq/check-bootstrap.py) through the mathematics stage. The transfer checks use their [own fixtures](../Tests/Trocq/Frozen/DeMorgan.v) before the later mathematics is available.

## The mathematical contracts

The tables use module prefixes from the compiled libraries. In the foundation table, for example, `Equality.eq` abbreviates `HoTTM.Foundation.Equality.eq`. All path equations below use this inductive equality. The public Trocq import exports its notation for `=`. [Notation binding](../Infra/Transfer/HoTTNotations.v) · [Native equality audit](../Tests/Trocq/EqualityAudit.v)

### The mathematical backend

The bootstrap ends at `Foundation.Equivalence`. Quivers, fibres, groupoid equality algebra and equivalences are available there. For a map `f : A → B`, the relation `HoTTM.Foundation.Quiver.function_relation f x y` is the equality `f x = y`. The map and equivalence registrations use this relation directly. At fixed endpoints `RelatedPair.pred (function_relation f) x y` reduces to the same equality. The total space `FunctionGraph f` additionally stores both endpoints. Fixing only the target gives the ordinary fibre and its existing contraction for an equivalence. The backend also uses converse, witness-retaining relational composition, action on equality with changed endpoints, and contractibility of the fibres of an equivalence. The truncated composition in later relational mathematics has a different universal property. It is formed by truncating precisely that witness type. The public Trocq relation strengths and the selection of translation rules are unchanged. [Relations](../Foundation/Quiver.v) · [Trocq graph](../Infra/Transfer/Common.v) · [Composition](../Infra/Transfer/generic/Param_trans.v) · [Fibres of equivalences](../Infra/Transfer/RelPaths.v)

The backend exports rules for HoTTM’s `Zero`, `One`, `Two`, naturals, sums, products, lists, and options. The two option registries are exercised in separate scopes. Ordinary mathematics uses `option` from `RocqNumberBridge`. The interoperability fixture independently derives rules for `Corelib.Init.Datatypes.option`. [Kernel dependency audit](external-dependencies.md)

### Substitution and relational transfer

`rewrite` uses the motive selected in the goal or hypothesis. For a transparent equality `ua e`, an element, a constant-domain or constant-codomain function, or an endomorphism has an explicit computational action. The arrow cases use Trocq’s existing covariant and contravariant maps. The criteria `substitution_realization` and `inverse_substitution_realization` prove agreement with transport by equality induction and the counit of univalence. An arbitrary motive retains its ordinary transport. The traversals serve different purposes. Rocq selects occurrences in a term for substitution. The native translator constructs an action using the selected relation and registered witnesses. [Bridge](../Infra/TrocqBridge.v) · [Checked computation laws](../Tests/Integration/SyntheticRewrite.v)

A printed universe instance can distinguish two occurrences that compute to the same term. In HoTTM natural addition, consider the following two left endpoints, with `0 < i < j < t`.

```coq
Nat.add@{b c} (Nat.add@{a b} x y) z
Nat.add@{i j} (Nat.add@{t t} x y) z
```

Rocq 9.1.1's `pattern` matches these constant heads structurally. The outer addition requests `b = i` and `c = j`. The inner one requests `a = t` and `b = t`. Together they require `i = t`. Checking the two terms by kernel conversion succeeds in the existing universe graph. The natural-number universe has irrelevant variance. Reduction of the open additions suffices even when all six levels are rigid. [Rocq occurrence matching](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/find_subterm.ml#L130-L147) · [Rocq pattern abstraction](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/tacred.ml#L1357-L1380)

The occurrence traversal first tries Rocq’s structural test. This instantiates flexible lemma parameters directly and keeps ordinary rewrites over large transparent proofs fast. If the structural test rejects a node with the same term shape, the matcher asks Rocq for conversion in the current universe graph and then for conversion with inferred constraints if necessary. Rocq still numbers occurrences, checks the dependent motive, and applies the original equality proof. Trocq receives that same motive for computational substitution. [Matcher](../Infra/plugin/hottm_rewrite.ml) · [Substitution tactic](../Infra/Tactics/rewrite.v) · [Dependent and mixed-instance regressions](../Tests/Integration/SyntheticRewrite.v)


In the arithmetic experiment `residue_eq_fin m nz` identifies the residue carrier with the finite index type. Rewriting a squaring function transports it to those indices by conjugation. The map from integers onto residues instead supports a split-surjection transfer. In topology a homeomorphism identifies the types of open sets using continuity in both directions. [Arithmetic](../Mathematics/Arithmetic/Residues.v) · [Applications](../Tests/Integration/ModularTransfer.v) · [Topology](../Mathematics/Topology/Homeomorphisms.v)

### From paths to equivalences

| Under `HoTTM.Foundation` | Mathematical use and consumers | What an interface change affects |
| --- | --- | --- |
| `Sig`, `Sig.pair`, `Sig.pr1`, `Sig.pr2` | Dependent pairs used for fibers, relation constructions, and the witnessed composites used by Trocq. `exists` exposes the constructor with the arguments expected by the derivation code. [BasicTypes](../Foundation/BasicTypes.v) | A representation or argument-order change reaches projections, pattern matches and the `trocq.exist` registration. |
| `Equality.eq`, `refl`, `eq_dom_rect`, `transport`, `ap`, `Eq.concat`, `Eq.inv` | Native paths, induction with one endpoint fixed, dependent transport and path algebra. Used from the graph fields through to universe rules. Rocq keys include `trocq.paths`, `trocq.paths_ind` and `trocq.ap`. [Equality](../Foundation/Equality.v) | Constructors, endpoints, motive shape and computation at reflexivity matter. Generated constructor injections apply `ap` to a field projection and recover the field path by equality induction. [Injections](../Infra/plugin/trocq_inductive.ml) |
| `PointwiseEquality.happly`, `Equivalence.funext`, `Equivalence.funext_equiv`, `Equivalence.happly_funext`, `Equivalence.funext_happly` | Evaluation sends a function path to pointwise paths. The forward map of `funext_equiv f g` extends a homotopy. Beta says `happly (funext_equiv f g h) = h`, and eta says `funext_equiv f g (happly p) = p`. The bridge registers the internal extension function and beta. For `trocq_path (funext f g)`, it uses the supplied equivalence in either direction. Eta is available to ordinary HoTTM proofs. [Pointwise equality](../Foundation/PointwiseEquality.v) · [Equivalence](../Foundation/Equivalence.v) | The signature of extension and the orientation of beta are checked by the backend. A change to eta alone does not change this registration contract. |
| `Equiv`, `Equiv.map`, `Equiv.inverse`, `Equiv.unit`, `Equiv.counit`, `Equiv.right_coherence` | For maps `f,g`, the laws are `x = g (f x)`, `f (g y) = y` and `ap f (unit x) = (counit (f x))⁻¹%_eq`. The constructive graph of an equivalence uses that last law for its reverse Map4 section. [Equivalence](../Foundation/Equivalence.v) · [Quiver proof](../Infra/Transfer/Common.v) | Changing fields or orientations affects the graph proof and construction of equivalences from relations. Clients projecting the maps can rely on their computation. |
| `Equivalence.idtoequiv`, `ua`, `ua_unit`, `ua_counit`, `ua_right_coherence`, `univalence_equiv` | Path induction gives the forward map `(A = B) → (A ≃ B)`. HoTTM supplies its inverse and coherence as foundation axioms. `univalence_equiv` packages them. They underlie derived extensionality and the relation-to-path construction. [Equivalence](../Foundation/Equivalence.v) | Changes to these laws reach the mathematical proofs in `RelPaths`. The tactic only needs the resulting checked relation-path interface. |

### Directional information in a relation

Fix `R : A → B → Type` and write `graph f a b` for `f a = b`. In the following table, `in` denotes `map_in_R` and `out` denotes `R_in_map`. Each row describes the actual fields of `Trocq.Hierarchy.MapN.Has R`. [Record definitions](../Infra/Transfer/Hierarchy.v.in)

| N | Contents |
| --- | --- |
| 0 | Empty record. The surrounding relation still supplies the family `R`. |
| 1 | A map `f : A → B`. |
| 2a | `f` and `in : ∀ a b, graph f a b → R a b`. |
| 2b | `f` and `out : ∀ a b, R a b → graph f a b`. |
| 3 | `f` and both conversions. |
| 4 | All Map3 fields and `R_in_mapK : ∀ a b r, in a b (out a b r) = r`. |

`Trocq.Param_lemmas.RmmRK` proves the other composite, `out a b (in a b p) = p`, by based path induction and path cancellation. This matters because the graph conversions really give an equivalence at level 4, including for higher paths. Level 3 supplies the conversions alone. The weakening order is `4 → 3 → {2a, 2b} → 1 → 0`. The two middle branches are incomparable. [Opposite composite](../Infra/Transfer/Param_lemmas.v) · [Class order](../Infra/plugin/trocq_class.ml)

`Trocq.Hierarchy.ParamMN.Rel A B` is a generated record with fields `R`, `covariant : MapM.Has R` and `contravariant : MapN.Has (sym_rel R)`, where `sym_rel R b a := R a b`. The digits are independent. For example `Param01.Rel A B` gives `comap : B → A`. The coercions forget fields so the same projections `Trocq.Hierarchy.map`, `comap`, `map_in_R`, `R_in_map` and their reverse versions work on stronger records. `Param44` is the module for the strongest of the 36 pairs. Its `Rel` is the full record and `Param44.R A B r` is the family inside it. The constructor and projection shapes are inputs to the native rule builder and user registrations. A representation change needs coordinated edits to both. [Hierarchy](../Infra/Transfer/Hierarchy.v.in) · [Record generator](../Infra/plugin/trocq_generate.ml)

### The full relation and native equality

| Qualified declaration | Construction and downstream use | Change-sensitive properties |
| --- | --- | --- |
| `Trocq.Hierarchy.id_Param44`, `Trocq.Common.equiv_to_param` | The identity relation uses native equality itself. An `e : A ≃ B` gives the full graph `λ a b ↦ e a = b` constructively. Ordinary transfers can register that graph immediately. [Hierarchy](../Infra/Transfer/Hierarchy.v.in) · [Common](../Infra/Transfer/Common.v) | The identity family at reflexivity and the graph's computational behavior feed later decoding and graph lemmas. |
| `Trocq.TypeWitness.eq_relation` | For `p : A = B`, transport `id_Param44 A` in `λ Y ↦ Param44.Rel A Y`. This is the decoder in the sort rules and the inverse map of the final equivalence. [TypeWitness](../Infra/Transfer/TypeWitness.v) | Computation at `refl` and the direction of transport matter. The registration type names this decoder. |
| `Trocq.RelPaths.relation_equivalence`, `relation_path` | Extract `map r` and `comap r` and prove the two inverse homotopies from the graph fields. Package the maps and their laws in a `QuasiInvertibleMap`. HoTTM’s `quasi_invertible_map_to_equiv` supplies the triangle law. Then `relation_path r := ua (relation_equivalence r)`. Strong sort rules consume the encoder. [RelPaths](../Infra/Transfer/RelPaths.v) | Its type, universes and compatibility with the chosen decoder are essential. It is possible to replace the proof of an inverse law while preserving these contracts. |
| `Trocq.RelPaths.relation_path_section`, `path_relation_section` | The first proves `relation_path (eq_relation p) = p` using path induction and `ua_unit`. The second proves `eq_relation (relation_path r) = r`. It uses `path_relation_graph`, `ua_counit`, equivalence of graph fibers and `param44_ext`. The latter upgrades equality of families to equality of records using `map4_unique` for a fixed family. [RelPaths](../Infra/Transfer/RelPaths.v) | Map4 at `Type` consumes the **second** equation. Registering the first in its place is a type error. The proofs of the internal uniqueness lemmas can be reorganized. |
| `Trocq.RelPaths.relation_path_equiv` | Packages both maps and both composites as `Param44.Rel A B ≃ (A = B)`. Adjointification provides the triangle. `HoTTM.Infra.TrocqBridge.equiv_to_param_path` identifies the path of an equivalence graph with `ua e`. [RelPaths](../Infra/Transfer/RelPaths.v) · [Bridge](../Infra/TrocqBridge.v) | This is a user-facing equivalence. Its forward and inverse projections compute to the encoder and decoder. A change to this packaged interface reaches clients and the projection tests. The generator consumes the smaller encoder/section pair. [Projection tests](../Tests/Trocq/UniverseTest.v) |

### Which evidence a generated rule takes

The directional source relations are `Trocq.Param_arrow.R_arrow` and `Trocq.Param_forall.R_forall`. For sections `f,f'` the latter asks, for each related `a,a'` and witness `r`, for a fiber witness relating `f a` and `f' a'`. The arrow is the constant-codomain case with its own rules. The following table describes **extra proof arguments** to the compiled constructors. The input relations and their required classes still have to be supplied. Use the strongest applicable row if either direction requires it. [Arrow proofs](../Infra/Transfer/Param_arrow.v.in) · [Dependent-product proofs](../Infra/Transfer/Param_forall.v.in) · [Sort proofs](../Infra/Transfer/TypeWitness.v)

| Direction required | Arrow or dependent product | `Type` |
| --- | --- | --- |
| Only 0, 1, 2a | No extensionality argument. | Weak dispatcher `Trocq.Param.PParamMN_Type` takes the two inner class tags. |
| 2b or 3, neither side 4 | `Trocq.Param_arrow.ParamMN_arrow_ext` or `Trocq.Param_forall.ParamMN_forall_ext` takes extension at the result fibers. Map3 also builds the equality-to-relation direction. | `Trocq.Param_Type.ParamMN_Type44` takes the encoder. The inner relation is `Param44.Rel`. Map3 uses `eq_relation` to decode. |
| 4 | The same constructor family takes inner extension, outer extension and beta for the inner extension. `Map4_forall_ext` applies extension under the related indices and uses `happly` on beta to prove its section. | The same constructor family also takes the section for the encoder. The reverse directional rule uses path inversion and its involution. |

`MN` in these names stands for concrete digits, e.g. `Trocq.Param_forall.Param44_forall_ext`. The class function `domain` reverses the two directions and computes the strength needed from each. The codomain retains the output class. For an output `01`, an arrow needs domain `10` and codomain `01`. A dependent product needs domain `2a0` and fibers `01`, since it must also construct evidence relating the indices. For output `2b0` both need `02a` and `2b0`. Changing these tables independently of the Rocq proofs can make generated applications ill-typed. [Dependencies](../Infra/plugin/trocq_class.ml) · [Function rule generator](../Infra/plugin/trocq_generate.ml)

## A registration's path to the kernel

1. **Compile the generic rule.** The generator pairs directional records. For example, `Param44_forall_ext` takes `funext_rule@{i j k}`, `funext_rule@{i k k}` and `funext_beta_rule@{i j k} ext`. The domain and fiber levels obey `i,j ≤ k`. A full sort rule takes `relation_type_eq@{i j}` and `relation_transport_section@{i j} code`, with `i < j`. Rocq checks these declarations. [Function signatures](../Infra/Transfer/Stdlib.v) · [Sort witnesses](../Infra/Transfer/TypeWitness.v)
2. **Register the witnesses.** The [bridge](../Infra/TrocqBridge.v) registers `Equivalence.eq_of_pt_eq` with `happly_funext` and `relation_path` with `path_relation_section`. The [registry](../Infra/plugin/trocq_registry.ml) checks polymorphism and the second witness against the type determined by the first. It stores global references in Rocq library objects. Section closure, module imports and undo determine which entries are visible.
3. **Translate a judgment.** To reduce a goal `G` to `G'`, the [translator](../Infra/plugin/trocq_translate.ml) needs `Param01.Rel G G'`. To move a hypothesis forward, it needs `Param10.Rel G G'`. It tries registered witnesses at fresh universe instances and checks target and strength requirements. The two extensionality arguments can have different instances while beta belongs to the inner instance. The [weakening projections](../Infra/plugin/trocq_rules.ml) preserve the relation.
4. **Finish the proof.** On a goal the [Ltac2 tactic](../Infra/Transfer/TrocqLtac2.v) refines with the reverse map applied to a hole of type `G'`. The completed term determines the transitive assumptions.

For a new uniform polynomial inductive, `Trocq Derive I.` constructs the binary family, its constructor witnesses and 36 lifts. Use `Trocq Derive I using R.` to supply the family. A repeat must agree with the active registration. The [derivation tests](../Tests/Trocq/NativeDerivation.v.in) and [template tests](../Tests/Trocq/NativeTemplates.v.in) exercise independent instances, failed registrations and rejection of indexed arities and mixed rigid and template parameters. [Indexed vectors](../Infra/Transfer/generic/Param_vector.v) use hand-proved rules.

## What to check after an edit

- **Statement and computation.** Besides the type, check the two projections of `relation_path_equiv` by reflexivity. A change to transparency, the identity graph or reduction at reflexivity can affect clients. [Projection tests](../Tests/Trocq/UniverseTest.v)
- **Selected term and assumptions.** `Trocq Audit` checks direct references in a declaration. `Trocq Check Isolation.` inspects loaded libraries. The [native audit](../Tests/Trocq/native_audit.py) checks the entire inventory of mathematical dependencies, including opaque bodies. `Print Assumptions` distinguishes the closed `equiv_to_param` and `eq_relation` from `relation_path`, which uses `ua`. The full-sort transfer uses `ua` and `ua_counit`. The packaged `relation_path_equiv` also uses `ua_unit`. [Assumption tests](../Tests/Trocq/check-univalence.py)
- **Universes.** `Set Printing Universes.` followed by `About` shows the generalized parameters and constraints. A [retained source-only build](native-trocq.md#inspecting-a-native-build) writes `*-contexts.tsv` and `*-constraints.tsv.gz` in the chosen directory. The [inspector](../Tests/Trocq/audit_contexts.py) distinguishes bounds between parameters from bounds involving fixed levels. High-universe clients use rigid lower bounds.
- **Coverage.** `make check-native` exercises [144 closed rule signatures](../Tests/Trocq/native_signatures.py), [54 strong function cases](../Tests/Trocq/check-funext.py), all 36 sort cases, the [class matrix](../Tests/Trocq/check-native-rules.py) and [native derivations](../Tests/Trocq/NativeFixtures/README.md). `make check-isolated` adds downstream mathematics, higher inductives and the executable guides. Both recheck compiled objects with `rocq check`.
