# Foundational dependency order

Start an ordinary development with `From HoTTM Require Import Foundation.` Each stage below exports its predecessor. For example, `Relation` includes `Logic` and the transfer machinery.

| Order | Stage | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [Tactics/All.v](../Infra/Tactics/All.v) | Ltac2 and HoTTM tactics. Mathematical tactics resolve their declarations when invoked. |
| 2 | [Notations.v](Notations.v) | Binders, function notation and mathematical scopes. |
| 3 | [BasicTypes.v](BasicTypes.v) | Dependent sums, coproducts, finite types and natural-number constructors. `Prod Inductive` and `Derive` are available here with `Sig` and `One`. |
| 4 | [Datatypes.v](../Infra/Datatypes.v) | The native `option` type. |
| 5 | [RocqNumberBridge.v](../Infra/RocqNumberBridge.v) | Decimal and hexadecimal literals for ℕ, digit operations in each radix, and conversions for Rocq’s reader and printer. |
| 6 | [Equality.v](Equality.v) | Synthetic equality, elimination, composition, transport and lifts. Digit operations are qualified in ordinary mathematics. |
| 7 | [Homotopy.v](Homotopy.v) | Pointwise equality, split maps, inverses and contractibility. |
| 8 | [Equivalence.v](Equivalence.v) | Equivalences, univalence and function extensionality. Last prerequisite of the Trocq backend. |
| 9 | [TrocqBridge.v](../Infra/TrocqBridge.v) | Trocq registrations, Ltac2 transfer, `trocq_path` and `Univalence Definition`. Equality notation comes from HoTTM. |
| 10 | [EqSquare.v](EqSquare.v) | Ordinary and dependent equality squares. |
| 11 | [EqCube.v](EqCube.v) | Ordinary and dependent equality cubes and their fillers. |
| 12 | [Logic.v](Logic.v) | Bundled propositions `hProp`, their predicate `isProp`, closure under dependent products, logical equivalences and classical principles. |
| 13 | [Set.v](Set.v) | The predicate that a type is a set. |
| 14 | [NaturalNumber.v](NaturalNumber.v) | Natural arithmetic, order and binary numeral syntax. |
| 15 | [Relation.v](Relation.v) | Binary relations, witnessed pairs `rel_pair`, endorelation arrows `rel_hom`, the equality equivalence relation, and laws of endorelations on an implicit carrier, including transitive incomparability. |
| 16 | [FreeEqGrpd.v](FreeEqGrpd.v) | Free equality groupoids, graph and relation presentations. Loads [graph elimination tactics](../Infra/Tactics/elim.v) after their rules exist. |
| 17 | [TrocqHITTranslation.v](../Infra/TrocqHITTranslation.v) | Elpi translation of higher inductive signatures into free equality groupoids. Provides `Higher Inductive` and its preview. |
| 18 | [BasicHigherInductiveTypes.v](BasicHigherInductiveTypes.v) | The interval, circle, suspension, coequalizer and pushout. Use `Circle.base` and `Circle.loop`. |
| 19 | [TypeSequence.v](TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 20 | [PropositionalTruncation.v](PropositionalTruncation.v) | Propositional reflection by a sequential colimit and mere density of type-valued relations. |
| 21 | [SmallImage.v](SmallImage.v) | Small images and their factorization. |
| 22 | [Truncation.v](Truncation.v) | Truncation levels and set reflection. |
| 23 | [Quotient.v](Quotient.v) | Set quotients of relations and descent. |
| 24 | [RelationalComposition.v](RelationalComposition.v) | Relation composition, its idempotence for transitive merely dense relations, images, quotient factorization, and the semiconnex, connex and cotransitive laws. |
| 25 | [Foundation.v](../Foundation.v) | The public import for ordinary mathematics, including all preceding facilities. |

The OCaml plugins and Ltac2 implementation compile independently. Predicate generation needs the dependent pair and unit from `BasicTypes`. Trocq compiles against the prefix through `Equivalence`, then the bridge exports the backend with HoTTM’s equality notation. The higher inductive frontend loads its translator once the graph eliminators exist. [Infrastructure files and their stages](../Infra/README.md)
