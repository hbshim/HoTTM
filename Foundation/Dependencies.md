# Foundational dependency order

Start an ordinary development with `From HoTTM Require Import Foundation.` Each stage below exports its predecessor. For example, `Relation` includes `Logic` and the transfer machinery. The table gives the cumulative import order, with file paths relative to `Foundation/`. The foundation itself is under active mathematical development. Mathematically, diagram algebra and base change are parallel developments over indexed hom-types. Their first joint applications here are iso-comma morphisms and lifts of whole diagrams. [Mathematical dependency and specialization](../docs/categorical-equality.md)

| Order | Stage | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [../Infra/Tactics/All.v](../Infra/Tactics/All.v) | Ltac2 and HoTTM tactics. Mathematical tactics resolve their declarations when invoked. |
| 2 | [./Notations.v](./Notations.v) | Binders, function notation and mathematical scopes. |
| 3 | [./BasicTypes.v](./BasicTypes.v) | Dependent sums, coproducts, lists, natural numbers with addition, and finite indices with empty-index elimination. `Prod Inductive`, `Print Structure`, `Print Prod Constructors` and `Derive` are available here with `Sig` and `One`. |
| 4 | [../Infra/RocqNumberBridge.v](../Infra/RocqNumberBridge.v) | Decimal and hexadecimal digit folds, unary and binary natural literals, and native `option` for signed readers. |
| 5 | [./Equality.v](./Equality.v) | Synthetic equality, elimination, composition and transport. Indexed constructor completion uses equality and transport from this stage. The two based eliminators support native `rewrite`. Digit operations are qualified in ordinary mathematics. |
| 6 | [./PointwiseEquality.v](./PointwiseEquality.v) | Pointwise equality, split maps, inverses, contractibility, fibres, pullbacks, reindexing and pasting of pullbacks. |
| 7 | [./Quiver.v](./Quiver.v) | Type-valued relations, witnessed composition and converse, indexed and total quivers, endpoint fibres, quiver morphisms, opposites, induced quivers and fixed-endpoint lifts of arrows. |
| 8 | [./Category.v](./Category.v) | Categories, functors, coherence, opposites and induced categories. Isomorphisms, categorical univalence, specified equivalences, products and terminal objects. Squares, pasting, cubes, natural transformations and the identity and composition of lifts. |
| 9 | [./Groupoid.v](./Groupoid.v) | Groupoids, cancellation, functoriality of inverses, reflections of squares, inverse lifts and their coherence. Iso-comma diagrams of groupoids, cell laws, projections and comparison. |
| 10 | [./EqualityAlgebra.v](./EqualityAlgebra.v) | `EqualityQuiver` (`EqQvr`), `EqualityCategory` (`EqCat`), `EqualityGroupoid` (`EqGrpd`), `equality_functor`, arbitrary-fibre squares, projection lift coordinates, relative inverse laws, displayed composition and displayed cells through cubes. |
| 11 | [./DependentEquality.v](./DependentEquality.v) | Transport coordinates for projection lifts, dependent application and their computation rules. Composition over a projection and the unit and composition laws over a coherent functor. |
| 12 | [./Equivalence.v](./Equivalence.v) | Equivalences, univalence, Sigma equality by decomposition of a projection lift, function extensionality, the object equality equivalence, pullback and iso-comma mapping properties, and coordinates for diagram lifts. Last prerequisite of the Trocq backend. |
| 13 | [../Infra/TrocqBridge.v](../Infra/TrocqBridge.v) | Trocq registrations, computational rewriting along univalence, Ltac2 transfer, `trocq_path` and `Univalence Definition`, including `pullback_cones` and its computational companion. Equality notation comes from HoTTM. |
| 14 | [./CubePasting.v](./CubePasting.v) | Transport between opposite faces, groupoid horns and pasting given a subdivision comparison. |
| 15 | [./EqualitySquare.v](./EqualitySquare.v) | Ordinary and dependent equality squares, also available as `EqSq` and `EqSqD`. |
| 16 | [./EqualityCube.v](./EqualityCube.v) | Ordinary and dependent equality cubes and their fillers, with the short names `EqCube` and `EqCubeD`. |
| 17 | [./Logic.v](./Logic.v) | Bundled propositions `HProp`, their predicate `is_prop`, closure under dependent products, logical equivalences, propositional excluded middle (`lem`) and derived double-negation elimination (`dne`). Terminal objects form a proposition in a categorically univalent category. |
| 18 | [./Set.v](./Set.v) | Sethood, hom-sets, extensionality for isomorphisms and transformations, functor categories and natural isomorphisms. |
| 19 | [./NaturalNumber.v](./NaturalNumber.v) | Natural arithmetic, order and binary numeral syntax. |
| 20 | [./Relation.v](./Relation.v) | Laws of endorelations, the equality equivalence relation and transitive incomparability. |
| 21 | [./FreeEqualityGroupoid.v](./FreeEqualityGroupoid.v) | Free equality groupoids, quiver and relation presentations. Loads the quiver elimination tactics from [../Infra/Tactics/elim.v](../Infra/Tactics/elim.v) after their rules exist. |
| 22 | [../Infra/TrocqHITTranslation.v](../Infra/TrocqHITTranslation.v) | Elpi translation of higher inductive signatures into free equality groupoids. Provides `Higher Inductive` and its preview. |
| 23 | [./BasicHigherInductiveTypes.v](./BasicHigherInductiveTypes.v) | The interval, circle, suspension, coequalizer and pushout. Use `Circle.base` and `Circle.loop`. |
| 24 | [./TypeSequence.v](./TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 25 | [./PropositionalTruncation.v](./PropositionalTruncation.v) | Propositional reflection by a sequential colimit, mere density of type-valued relations and essential surjectivity of functors. |
| 26 | [./SmallImage.v](./SmallImage.v) | Small images and their factorization. |
| 27 | [./Truncation.v](./Truncation.v) | Truncation levels and set reflection. |
| 28 | [./Quotient.v](./Quotient.v) | Set quotients of relations and descent. |
| 29 | [./RelationalComposition.v](./RelationalComposition.v) | Relation composition, its idempotence for transitive merely dense relations, images, quotient factorization, and the semiconnex, connex and cotransitive laws. |
| 30 | [../Foundation.v](../Foundation.v) | The public import for ordinary mathematics, including all preceding facilities. |

The optional [interface for faces, iterated attachments, recursive and indexed declarations](../Mathematics/HigherCells.v) imports the foundation. Its attachment lemmas use the graph constructions at stage 23.

The OCaml plugins and Ltac2 implementation compile independently. `BasicTypes` loads the structure plugin before declaring `Sig`. Its two predicates each reduce to `B x`, so neither needs a prior dependent sum or unit. Packing multiple remaining fields uses `Sig`, and an empty completion uses `One`. Trocq's build imports the [private vocabulary adapter](../Infra/TrocqPointwise.v) for the vendored inverse names. Trocq compiles against the prefix through `Equivalence`, then the bridge exports the backend with HoTTM’s equality notation. The higher inductive frontend loads its translator once the quiver eliminators exist. [../Infra/README.md](../Infra/README.md) lists the infrastructure files and their stages.

Proof General prepares a script's prerequisites through the same guarded build. The optional [Embark actions](../Infra/emacs/hottm-pg-embark.el) and [completion at point](../Infra/emacs/hottm-pg-discovery.el) belong to the development environment. [Editor workflow](../Infra/emacs/README.md#continuing-a-hottm-proof)
