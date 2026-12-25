# Foundational dependency order

Start an ordinary development with `From HoTTM Require Import Foundation.` Each stage below exports its predecessor. For example, `Relation` includes `Logic` and the transfer machinery. The table gives the cumulative import order, with file paths relative to `Foundation/`. The foundation itself is under active mathematical development. Mathematically, diagram algebra and base change are parallel developments over indexed hom-types. Their first joint applications here are iso-comma morphisms and lifts of whole diagrams. [Mathematical dependency and specialization](../docs/categorical-equality.md)

| Order | Stage | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [../Infra/Tactics/All.v](../Infra/Tactics/All.v) | Ltac2 and HoTTM tactics. Mathematical tactics resolve their declarations when invoked. |
| 2 | [./Notations.v](./Notations.v) | Binders, function notation and mathematical scopes. |
| 3 | [./BasicTypes.v](./BasicTypes.v) | Dependent sums, coproducts, lists, natural numbers with addition, and finite indices with empty-index elimination. `Prod Inductive`, `Print Structure`, `Print Prod Constructors` and `Derive` are available here with `Sig` and `One`. |
| 4 | [../Infra/RocqNumberBridge.v](../Infra/RocqNumberBridge.v) | Decimal and hexadecimal digit folds, unary and binary natural literals, and native `option` for signed readers. |
| 5 | [./Equality.v](./Equality.v) | Synthetic equality, elimination, composition and transport. Indexed constructor completion uses equality and transport from this stage. The two based eliminators support native `rewrite`. Digit operations are qualified in ordinary mathematics. |
| 6 | [./Homotopy.v](./Homotopy.v) | Pointwise equality, split maps, inverses and contractibility. |
| 7 | [./Quiver.v](./Quiver.v) | Type-valued relations, witnessed composition and converse, indexed and total quivers, endpoint fibres, quiver morphisms, opposites and induced quivers. |
| 8 | [./Categories.v](./Categories.v) | Flat inheritance for categories, groupoids and functors, independent object and hom universes, duality, inverse preservation and finite coherence. |
| 9 | [./GroupoidAlgebra.v](./GroupoidAlgebra.v) | Witnessed squares, pasting, whiskering and the six-route cube and its image under a coherent functor. |
| 10 | [./BaseChange.v](./BaseChange.v) | Fibres, pullbacks, their pasting, and fixed-endpoint morphism lifts. |
| 11 | [./EqualityAlgebra.v](./EqualityAlgebra.v) | Equality groupoids, arbitrary-fibre squares and the coordinate equivalence for projection lifts. |
| 12 | [./DependentEquality.v](./DependentEquality.v) | Transport coordinates for projection lifts, dependent application and their computation rules. |
| 13 | [./Equivalence.v](./Equivalence.v) | Equivalences, univalence, Sigma equality by decomposition of a projection lift, and function extensionality. Last prerequisite of the Trocq backend. |
| 14 | [../Infra/TrocqBridge.v](../Infra/TrocqBridge.v) | Trocq registrations, computational rewriting along univalence, Ltac2 transfer, `trocq_path` and `Univalence Definition`. Equality notation comes from HoTTM. |
| 15 | [./CubePasting.v](./CubePasting.v) | Transport between opposite faces, groupoid horns and pasting given a subdivision comparison. |
| 16 | [./IsoComma.v](./IsoComma.v) | Iso-comma quivers, groupoids under the stated cell hypotheses, and mapping properties for pullbacks and functor cones. |
| 17 | [./DiagramLifts.v](./DiagramLifts.v) | Relative unit and composition laws, lifted squares and the six-face lifting family for cubes. |
| 18 | [./EqualitySquare.v](./EqualitySquare.v) | Ordinary and dependent equality squares. |
| 19 | [./EqualityCube.v](./EqualityCube.v) | Ordinary and dependent equality cubes and their fillers. |
| 20 | [./Logic.v](./Logic.v) | Bundled propositions `HProp`, their predicate `is_prop`, closure under dependent products, logical equivalences, propositional excluded middle (`lem`) and derived double-negation elimination (`dne`). |
| 21 | [./Set.v](./Set.v) | The predicate that a type is a set. |
| 22 | [./NaturalNumber.v](./NaturalNumber.v) | Natural arithmetic, order and binary numeral syntax. |
| 23 | [./Relation.v](./Relation.v) | Laws of endorelations, the equality equivalence relation and transitive incomparability. |
| 24 | [./FreeEqGrpd.v](./FreeEqGrpd.v) | Free equality groupoids, quiver and relation presentations. Loads the quiver elimination tactics from [../Infra/Tactics/elim.v](../Infra/Tactics/elim.v) after their rules exist. |
| 25 | [../Infra/TrocqHITTranslation.v](../Infra/TrocqHITTranslation.v) | Elpi translation of higher inductive signatures into free equality groupoids. Provides `Higher Inductive` and its preview. |
| 26 | [./BasicHigherInductiveTypes.v](./BasicHigherInductiveTypes.v) | The interval, circle, suspension, coequalizer and pushout. Use `Circle.base` and `Circle.loop`. |
| 27 | [./TypeSequence.v](./TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 28 | [./PropositionalTruncation.v](./PropositionalTruncation.v) | Propositional reflection by a sequential colimit and mere density of type-valued relations. |
| 29 | [./SmallImage.v](./SmallImage.v) | Small images and their factorization. |
| 30 | [./Truncation.v](./Truncation.v) | Truncation levels and set reflection. |
| 31 | [./Quotient.v](./Quotient.v) | Set quotients of relations and descent. |
| 32 | [./RelationalComposition.v](./RelationalComposition.v) | Relation composition, its idempotence for transitive merely dense relations, images, quotient factorization, and the semiconnex, connex and cotransitive laws. |
| 33 | [./Category.v](./Category.v) | Isomorphisms, categorical univalence, product and functor categories, natural isomorphisms, specified equivalences and terminal objects. The earlier diagram algebra also applies to higher hom-types. |
| 34 | [../Foundation.v](../Foundation.v) | The public import for ordinary mathematics, including all preceding facilities. |

The optional [interface for faces, iterated attachments, recursive and indexed declarations](../Mathematics/HigherCells.v) imports the foundation. Its attachment lemmas use the graph constructions at stage 26. The cumulative order is unchanged.

The OCaml plugins and Ltac2 implementation compile independently. Predicate generation needs the dependent pair and unit from `BasicTypes`. Trocq compiles against the prefix through `Equivalence`, then the bridge exports the backend with HoTTM’s equality notation. The higher inductive frontend loads its translator once the quiver eliminators exist. [../Infra/README.md](../Infra/README.md) lists the infrastructure files and their stages.

Proof General prepares a script's prerequisites through the same guarded build. The optional [Embark actions](../Infra/emacs/hottm-pg-embark.el) and [completion at point](../Infra/emacs/hottm-pg-discovery.el) belong to the development environment. [Editor workflow](../Infra/emacs/README.md#continuing-a-hottm-proof)
