# HoTTM

## Read the mathematics

Start with the **[mathematical reference](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md)**. Eight topics run from homotopy type theory to metric spaces. Each entry gives a short reminder. Choose **Checked types** for the precise statement with its hypotheses, or follow the Rocq name to the source.

**[Ordinary mathematics with and without HoTT](https://github.com/hbshim/HoTTM/blob/main/docs/ordinary-mathematics.md)** asks when we can use a limit without choosing a representative, why a square root cannot be chosen continuously around a circle, and which calculations survive a change of representation. The essay includes the Rocq examples.

For example, see [limits of real sequences](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/analysis.md#65-limits-of-real-sequences) for why a bound on a Cauchy tail still holds at the limit. [The real line](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/metrics.md#84-the-real-line) gives the same estimate in terms of distance.

The experimental guides to [number systems](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md) and [general topology](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) develop the mathematics through worked examples and link to the full declaration indexes.

## Motivation and foundational philosophy

HoTTM explores how mathematics develops when homotopy type theory (HoTT) is treated as a genuine working foundation, rather than merely as a formal language for expressing mathematics developed under another foundation.

Much of its foundation has been designed and developed by hand, taking the mathematical exposition of HoTT as its starting point rather than existing formal implementations. Particular emphasis is placed on synthetic equality, substitution, and conceptual clarity, while retaining the familiar language and conventions of ordinary mathematics. Both the univalence axiom (UA) and classical logic are actively embraced and exploited as mathematical resources.

### AI-assisted mathematical development

An important aspect of HoTTM is the active use of artificial intelligence in mathematical reasoning and discovery.

Mathematical training inevitably shapes the arguments that occur naturally to a mathematician. Familiar patterns of reasoning may persist even when working within a fundamentally different mathematical framework. During the earlier development of HoTTM, I observed that AI, when directed to reason internally within its foundation, produced mathematical arguments that exploited the structure of HoTT more naturally than some of the arguments suggested by my own training in conventional mathematics.

This observation has motivated a deliberate methodology of independent mathematical development. Mathematical literature may provide motivation, definitions, and theorem statements, but consultation of existing proofs and alternative formalization libraries is explicitly prohibited in independent developments. The arguments are instead developed within HoTTM, drawing upon its own foundational structures and accumulated mathematics.

The reconstruction of established mathematics is not, however, the ultimate objective. It serves both to develop mathematical infrastructure and to explore the expressiveness of the foundation. The broader ambition is to pursue original mathematical questions, constructions, and results arising naturally from the mathematical perspective of HoTT itself.

### Mathematical judgment

Despite the remarkable efficiency of AI in constructing proofs and developing substantial bodies of mathematics, I do not regard AI, at its present stage, as capable of being the sole practitioner of mathematics.

Its shortcomings are particularly apparent in the conceptual organization, arrangement, and presentation of mathematical material. Formal verification establishes the validity of an argument, but does not establish the mathematical quality of a definition, the naturalness of a construction, or the significance of a theorem.

The mathematics developed with AI therefore remains subject to my continuing examination, revision, and reorganization. Human mathematical judgment is an integral part of the project, alongside the active exploitation of AI’s mathematical capabilities.

The objective is neither automated formalization nor the delegation of mathematical practice to artificial intelligence, but the development of mathematics within a rich foundational environment in which both human and artificial mathematical reasoning can contribute to discovery.

## Development status

HoTTM is a research project under continuous development, including its Foundation. Public commits are snapshots for mathematical review. The arithmetic developments and general topology are experimental. When citing a definition or relying on its interface, identify the commit. Notation, statements and proofs can change.

## Foundational commitments in practice

**HoTTM’s foundation is a mathematical commitment.** A topologist proving a closure theorem can use excluded middle, just as they can use substitution or univalence. A single import, `From HoTTM Require Import Foundation.`, supplies the cumulative foundation and its proof tools. Subsequent subjects choose their own mathematical dependencies. The Rocq proof assistant records the axioms that actually occur in each proof. [Foundation order](Foundation/Dependencies.md) · [Mathematical manual](docs/HoTTM-manual.md#classical-logic)

### Classical propositions and higher equality

A proposition is a type in which any two witnesses are equal. HoTTM accepts excluded middle for every such proposition $P$. Either $P$ holds or assuming it yields a contradiction. Consequently a proof of $\neg\neg P$ suffices to prove $P$. An arbitrary type can carry data and distinct equalities between its elements. Its mere inhabitation can be decided as a proposition, but that decision supplies no chosen element of the original type. Excluded middle is assumed for propositions, and double-negation elimination for propositions is derived from it. The axiom of choice remains a separate foundational decision. This use of classical logic is the propositional formulation in the HoTT Book. [Logic](Foundation/Logic.v) · [HoTT Book, §§3.2, 3.4, 3.8](https://homotopytypetheory.org/book/)

[Propositional resizing](docs/propositional-resizing.md) uses this decision to represent each proposition by the unit or empty type at level 0. Import `HoTTM.Mathematics.PropositionalResizing` for the equivalence of proposition universes and the two-valued classifier of predicates.

The distinction is visible in theorems about relations. Cotransitivity says that from $xRz$ one may infer $xRy$ or $yRz$. It implies negative transitivity by applying that disjunction to a pair of refutations. The converse uses double-negation elimination on the proposition expressing the disjunction. Both results are available in the same environment. `Print Assumptions` singles out the converse as using `lem`. [Relation laws](Foundation/RelationalComposition.v)

The [mathematical language](docs/declaration-language.md) loads automatically. Write `Structure` for flat data, `Inductive` for ordinary constructors and generating paths, and `Prop` or `Set` for the predicative universes of propositions and sets. `Prop@{u}`, `Set@{u}` and `Type@{u}` make the level explicit. [Foundational order](Foundation/Dependencies.md) · [Transfer universe matrix](docs/trocq-universes.tsv)

### Familiar mathematics in a dependent language

HoTTM uses *section*, *fibre*, *lift* and *cocone* when these name the mathematics being expressed. Equality squares and cubes are diagrams in the equality groupoid of a type. A dependent equality is a lift along the projection of a family. Decomposing an arrow into its image and a lift gives equality in a dependent sum. Lifting whole diagrams gives dependent squares and cubes, and passing to the opposite category gives dual laws. A square can thus have group elements as its edges. For example, cancellation on one side in a groupoid gives cancellation on the other through the opposite groupoid. The general theory earns its place by explaining several results with one argument. [Categorical reconstruction](docs/categorical-equality.md) · [Terminology dictionary](docs/terminology.md)

Univalence turns an equivalence of types into an equality. Substitution along that equality carries a family of operations and its laws together. When the maps are the point of a theorem, as in a universal property, HoTTM also gives the explicit equivalence. Its maps can compute on inputs even when transport along the univalent equality agrees with them only by a proved equality. Trocq uses this relationship to transfer mathematical results. [Equality and equivalence](Foundation/Equivalence.v) · [Worked transfer](docs/trocq-tutorial.md)

The size of a family of objects and the size of each member answer different questions. A category can have a large type of objects and small hom-types. HoTTM therefore keeps its object and hom universes independent. A total type of arrows actually stores both endpoints and the arrow, so a universe containing all three is appropriate there. Globally enabling Rocq’s `-indices-matter` would impose size constraints even on inductive families where an index merely specifies the fibre. [Indexed and total quivers](Foundation/Quiver.v) · [Universe policy and example](docs/universe-minimization.md#indices-and-fibres)

### A comparison with Coq-HoTT

An earlier phase of HoTTM compared selected developments with Coq-HoTT and adapted some of its proofs. The relevant source files record those contributions. [Sources and attribution](docs/native-mathematics.md#source-and-attribution)

| Aspect | Coq-HoTT | HoTTM |
| --- | --- | --- |
| Foundation | Selectable libraries and a broad convenience import | One mathematical environment, `HoTTM.Foundation` |
| Foundational dependencies | Explicit imports of the files used | Each stage exports its predecessor |
| Univalence | A typeclass assumption tracked theorem by theorem in the core | An accepted principle from equivalences onward |
| Infrastructure | Tactics and facilities provided by the chosen imports | Numerals, tactics, transfer and higher inductive commands enter the foundation cumulatively |
| Mathematical development | Can expose which principles a theorem needs | Can use the accepted foundation throughout an argument |
| Equality | Identity types, path induction and their homotopical interpretation | Synthetic equality and substitution guide the formulation of results |
| Terminology | Type-theoretic and homotopical vocabulary | Categorical and ordinary mathematical counterparts, such as *section* and *cocone* |
| Mathematical structures | [Records and typeclasses](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/theories/Basics/Equivalences.v#L10-L12), including for equivalences | Prefers [flat inductive bundles](docs/derive-predicates.md) with projections and generated predicates |
| Later mathematical libraries | Selective subject dependencies | Selective subject dependencies |

Coq-HoTT asks contributors to “Require exactly what the file uses”. Its style guide says that “imports should not be re-exported, by default” so that dependencies remain visible. [Contributor instructions](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/AGENTS.md#L51-L55) · [Style guide §8](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/doc/STYLE.md#L983-L992)

Coq-HoTT also aims to “keep track of which theorems depend on the axioms”. Its main import preserves “tracking usage of [Univalence] and [Funext] theorem-by-theorem”. For example, `path_universe_uncurried` takes a univalence instance. A downstream library can choose the global instance supplied by `HoTT.Axioms.Univalence`. [Style guide §4](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/doc/STYLE.md#L552-L560) · [Main import](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/theories/HoTT.v#L208-L212) · [Universe paths](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/theories/Types/Universe.v#L37-L45) · [Global instance](https://github.com/HoTT/Coq-HoTT/blob/c28ab3b70f6ad124b94286f0798b3c34d98e8c8f/theories/Axioms/Univalence.v#L3-L6)

Tracking hypotheses explicitly is valuable when the strength of a theorem is the subject of study. HoTTM makes that inquiry possible through proof inspection while keeping the statements of ordinary mathematics focused on the objects at hand.

## Experimental mathematical developments

### Arithmetic

Use `From HoTTM.Mathematics.Arithmetic Require Import Polynomials.` and `Local Open Scope polynomial_scope.` to compute in ℤ[X]. The product `(X + 2) * (X - 3)` reduces to `⟦-6; -1; 1⟧`. The coefficients start at degree zero. [Signed integers and polynomials](docs/arithmetic.md)

The [arithmetic modules](Mathematics/Arithmetic.v) also supply Euclidean division and Bézout witnesses. Signed arithmetic and division compute directly. An equivalence with formal differences lets Trocq transfer ring laws to signed integers and certified division back to formal differences. The two earlier developments use the formal differences throughout.

- **The fundamental theorem of arithmetic.** The [arithmetic and algebra guide](docs/number-systems.md) traces the construction from formal differences of natural numbers and the comparison with signed integers. It studies what it takes to express unique factorization in the integer ring and recover uniqueness of prime factors for a natural number up to reordering. [FundamentalTheoremOfArithmetic.v](Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v)
- **Fermat’s little theorem.** This application shares the integer arithmetic and Bézout algorithm with factorization. It explores how to count a finite type given the mere existence of an enumeration, relate the orders of a finite group and a subgroup using cosets, and prove congruences in residue rings. The equivalence with finite indices supplies the computational maps for rewriting modular operations. The worked examples classify squares and cubes modulo seven and give the obstruction to three nonzero cubes modulo nine. [FermatLittleTheorem.v](Mathematics/NumberTheory/FermatLittleTheorem.v)

### Number systems

The experimental [number systems](docs/number-systems.md) include ordered
fractions, Dedekind cuts, regular Cauchy approximations and their comparison.
The square root of two supplies computable rational bounds and a locator.
Use `From HoTTM.Mathematics Require Import NumberSystems.` for complex
numbers and Hamilton quaternions over the real field, including both norms.
The [concrete examples](Tests/Integration/OrderedTower.v) distinguish
coordinate computations from proved identities.

### General topology

The experimental topology development covers open sets, neighborhoods, bases, continuity, subspaces, products, quotients and attachments. Its unbundled interface lets several topologies share a carrier. For example, the classical closure theorem identifies the complement of the interior of the complement with the intersection of all closed supersets. [General topology guide](docs/general-topology.md) · [Public module](Mathematics/GeneralTopology.v)

The [metric chapter](docs/general-topology/metrics.md) connects the real line, metric balls and uniform spaces. For a discrete space, the chosen small representative of the interior reduces to the subset itself.

```coq
From HoTTM.Mathematics Require Import GeneralTopology.

Example discrete_interior_example {X : Type} (A : Subset X) :
  small_interior (discrete_interiors X) A = A := refl A.
```

## Category theory

The foundation exports categories and functors, isomorphisms, categorical univalence, functor categories and terminal objects. Specify `has_hom_sets C` for ordinary hom-sets. Neither the object type nor its equality types are assumed discrete. The further development includes both forms of Yoneda, an enlarged-universe Rezk completion, limits, adjunctions, monads and Kan extension along a left adjoint. The category of topological spaces uses the project's existing topologies and continuous maps. [Categories](Foundation/Category.v) · [Groupoids](Foundation/Groupoid.v) · [Hom-sets and functor categories](Foundation/Set.v) · [Category theory](Mathematics/CategoryTheory.v) · [Mathematical guide](docs/HoTTM-manual.md#ordinary-and-univalent-categories)

## Foundations and proof tools

Start an ordinary mathematical development with one import.

```coq
From HoTTM Require Import Foundation.
```

HoTTM calls its general structures `Category` and `Groupoid`. The size of a hom-type and the assertion that it is a set are separate properties. Diagram algebra studies squares and cubes of arbitrary arrows. Base change studies pullbacks and the fibres of an arrow map. These constructions meet in the lifting of a specified diagram. Taking the equality groupoid of a type recovers equality diagrams, and lifting along a dependent projection gives Sigma equality. This works for types with higher equalities. The foundation exports both developments in one linear sequence. [Categorical equality and its coherence hypotheses](docs/categorical-equality.md) · [Ordered foundation](Foundation/Dependencies.md)

The foundation runs from identity types, substitution and equivalences through higher inductive types, truncations and set quotients. Add subject libraries such as general topology as needed. [Doing mathematics in HoTTM](docs/HoTTM-manual.md) · [Infrastructure files](Infra/README.md) · [Mathematical library and source credits](docs/native-mathematics.md) · [Higher inductive types](docs/higher-inductives.md)

The optional Emacs module supplies live Rocq type information, named-field insertion, source navigation and Dune-backed Proof General sessions. [Installation and editing commands](Infra/emacs/README.md)

The mathematical backend uses HoTTM’s native datatypes and equality. The dependency inventory distinguishes the libraries loaded by Rocq’s tools from the constants appearing in mathematical proofs. [External dependencies and kernel audit](docs/external-dependencies.md)

The manual’s examples can be stepped through in Proof General. They show how to choose an elimination motive, descend operations to a quotient and verify computation rules. When writing a proof, `eq_elim? p.` displays the path-induction rules available for `p` in the current context. [Manual examples](docs/examples/Manual.v) · [Equality elimination](docs/equality-elimination.md) · [Proof tactics](docs/tactics.md)

The [native Trocq backend](docs/native-trocq.md) transfers results across relations and equivalences using HoTTM’s equality. Ordinary `rewrite` performs synthetic substitution and computes conjugation along a transparent univalent identification. Trocq also transfers judgements across one-way relations. The developer reference covers registration, universe audits and kernel checks. [Trocq tutorial](docs/trocq-tutorial.md) · [Implementation and tests](docs/native-trocq.md)

The [mathematical naming guide](docs/naming.md) distinguishes laws on fixed objects, bundled structures and identifications by equality or equivalence.

A browsable Obsidian reference follows the foundation and the subject libraries in source order. It places kernel-checked computation clauses and linked propositional laws beside the declarations, with diagrams and separate notes for personal annotations. [Generate the mathematical reference](docs/mathematical-reference.md)

## Build and check

With Git and Nix (flakes enabled), clone the repository and build it in the pinned Rocq 9.1.1 environment. Make keeps compiled objects in a local cache for each checkout. [Installation and verification](docs/build-portability.md)

```sh
git clone https://github.com/hbshim/HoTTM.git
cd HoTTM
nix develop --command make -j8 all
```

For individual checks, enter `nix develop` and run the matching target.

| Command | Scope |
| --- | --- |
| `make -j8 foundations` | Build the public `HoTTM.Foundation` library. |
| `make -j8 integration` | Check public imports, computation rules, rewriting, modular transfer, topology and the executable guides. |
| `make -j8 check-kernel` | Build the project and independently recheck every compiled project library with Rocq. |
| `dune build @docs/examples/runtest` | Compile the mathematical manual and Trocq tutorial and check the shared terminology table. |
| `make -j8 trocq` | Build the core and install the native Trocq backend in the local cache. |
| `make -j8 check-isolated` | Build and test Trocq with a private installation and check its compiled proofs. |

## Licensing

The repository is publicly readable. A general reuse license for the original HoTTM code and writing is still undecided. Material from Coq-HoTT, Rocq and Trocq carries its own licenses and credits. [Licensing and third-party notices](LICENSE.md)
