# Foundational dependency order

Start an ordinary development with `From HoTTM Require Import Foundation.` Each stage below exports its predecessor. For example, `Relation` includes `Logic` and the transfer machinery.

| Order | Stage | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [Tactics/All.v](../Infra/Tactics/All.v) | Ltac2 and HoTTM tactics. Mathematical tactics resolve their declarations when invoked. |
| 2 | [Notations.v](Notations.v) | Binders, function notation and mathematical scopes. |
| 3 | [BasicTypes.v](BasicTypes.v) | Dependent sums, coproducts, finite types and natural-number constructors. `Prod Inductive` and `Derive` are available here with `Sig` and `One`. |
| 4 | [Datatypes.v](../Infra/Datatypes.v) | The native `option` type. |
| 5 | [RocqNumberBridge.v](../Infra/RocqNumberBridge.v) | Decimal and hexadecimal literals for ℕ, digit operations in each radix, and conversions for Rocq’s reader and printer. |
| 6 | [Equality.v](Equality.v) | Synthetic equality, elimination, composition and transport. Digit operations are qualified in ordinary mathematics. |
| 7 | [Homotopy.v](Homotopy.v) | Pointwise equality, split maps, inverses and contractibility. |
| 8 | [Graphs.v](Graphs.v) | Type-valued relations, indexed and total graphs, endpoint fibres, graph maps, opposites and reindexing. |
| 9 | [Categories.v](Categories.v) | Wild categories, groupoids, functors, duality, inverse preservation and finite coherence. |
| 10 | [GroupoidAlgebra.v](GroupoidAlgebra.v) | Witnessed squares, pasting, whiskering and the six-route cube and its image under a coherent functor. |
| 11 | [BaseChange.v](BaseChange.v) | Fibres, pullbacks, their pasting, and fixed-endpoint morphism lifts. |
| 12 | [EqualityAlgebra.v](EqualityAlgebra.v) | Equality groupoids, arbitrary-fibre squares and the coordinate equivalence for projection lifts. |
| 13 | [DependentEquality.v](DependentEquality.v) | Transport coordinates for projection lifts, dependent application and their computation rules. |
| 14 | [Equivalence.v](Equivalence.v) | Equivalences, univalence, Sigma equality by decomposition of a projection lift, and function extensionality. Last prerequisite of the Trocq backend. |
| 15 | [TrocqBridge.v](../Infra/TrocqBridge.v) | Trocq registrations, Ltac2 transfer, `trocq_path` and `Univalence Definition`. Equality notation comes from HoTTM. |
| 16 | [CubePasting.v](CubePasting.v) | Transport between opposite faces, groupoid horns and pasting in all three directions. |
| 17 | [IsoComma.v](IsoComma.v) | Iso-comma diagrams, maps into them, and the mapping property of pullbacks. |
| 18 | [DiagramLifts.v](DiagramLifts.v) | Relative unit and composition laws, lifted squares and the six-face lifting family for cubes. |
| 19 | [EqSquare.v](EqSquare.v) | Ordinary and dependent equality squares. |
| 20 | [EqCube.v](EqCube.v) | Ordinary and dependent equality cubes and their fillers. |
| 21 | [Logic.v](Logic.v) | Bundled propositions `hProp`, their predicate `isProp`, closure under dependent products, logical equivalences and classical principles. |
| 22 | [Set.v](Set.v) | The predicate that a type is a set. |
| 23 | [NaturalNumber.v](NaturalNumber.v) | Natural arithmetic, order and binary numeral syntax. |
| 24 | [Relation.v](Relation.v) | Laws of endorelations, the equality equivalence relation and transitive incomparability. |
| 25 | [FreeEqGrpd.v](FreeEqGrpd.v) | Free equality groupoids, graph and relation presentations. Loads [graph elimination tactics](../Infra/Tactics/elim.v) after their rules exist. |
| 26 | [TrocqHITTranslation.v](../Infra/TrocqHITTranslation.v) | Elpi translation of higher inductive signatures into free equality groupoids. Provides `Higher Inductive` and its preview. |
| 27 | [BasicHigherInductiveTypes.v](BasicHigherInductiveTypes.v) | The interval, circle, suspension, coequalizer and pushout. Use `Circle.base` and `Circle.loop`. |
| 28 | [TypeSequence.v](TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 29 | [PropositionalTruncation.v](PropositionalTruncation.v) | Propositional reflection by a sequential colimit and mere density of type-valued relations. |
| 30 | [SmallImage.v](SmallImage.v) | Small images and their factorization. |
| 31 | [Truncation.v](Truncation.v) | Truncation levels and set reflection. |
| 32 | [Quotient.v](Quotient.v) | Set quotients of relations and descent. |
| 33 | [RelationalComposition.v](RelationalComposition.v) | Relation composition, its idempotence for transitive merely dense relations, images, quotient factorization, and the semiconnex, connex and cotransitive laws. |
| 34 | [Foundation.v](../Foundation.v) | The public import for ordinary mathematics, including all preceding facilities. |

The OCaml plugins and Ltac2 implementation compile independently. Predicate generation needs the dependent pair and unit from `BasicTypes`. Trocq compiles against the prefix through `Equivalence`, then the bridge exports the backend with HoTTM’s equality notation. The higher inductive frontend loads its translator once the graph eliminators exist. [Infrastructure files and their stages](../Infra/README.md)

Groupoid algebra and base change both start mathematically from indexed hom-types and their maps. Their consecutive positions implement the single cumulative import. Base change of maps and the fibre of an arrow map use no commutative-cell constructions. Iso-comma morphisms and lifts of entire diagrams use both branches.
