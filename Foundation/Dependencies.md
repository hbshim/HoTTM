# Foundational dependency order

Start an ordinary development with `From HoTTM Require Import Foundation.` Each stage below exports its predecessor. For example, `Relation` includes `Logic` and the transfer machinery.

| Order | Stage | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [Tactics.v](../Infra/Tactics.v) | Ltac2 and HoTTM tactics. Mathematical tactics resolve their declarations when invoked. |
| 2 | [Notations.v](Notations.v) | Binders, function notation and mathematical scopes. |
| 3 | [BasicTypes.v](BasicTypes.v) | Dependent sums, coproducts, finite types and natural-number constructors. `Prod Inductive` and `Derive` are available here with `Sig` and `One`. |
| 4 | [Datatypes.v](../Infra/Datatypes.v) | The native `option` type. |
| 5 | [Number.v](../Infra/Number.v) | Unary natural-number literals in decimal and hexadecimal, and conversions between representations. |
| 6 | [DecimalDigits.v](../Infra/DecimalDigits.v) | Decimal digit operations. |
| 7 | [HexadecimalDigits.v](../Infra/HexadecimalDigits.v) | Hexadecimal digit operations. |
| 8 | [Equality.v](Equality.v) | Synthetic equality, elimination, composition, transport and lifts. Digit operations are qualified in ordinary mathematics. |
| 9 | [Homotopy.v](Homotopy.v) | Pointwise equality, split maps, inverses and contractibility. |
| 10 | [Equivalence.v](Equivalence.v) | Equivalences, univalence and function extensionality. Last prerequisite of the Trocq backend. |
| 11 | [Bridge.v](../Infra/Trocq/Bridge.v) | Trocq registrations, Ltac2 transfer, `trocq_path` and `Univalence Definition`. Equality notation comes from HoTTM. |
| 12 | [Byte.v](../Infra/Byte.v) | Bytes, their bit representation and their identification by univalence. |
| 13 | [EqSquare.v](EqSquare.v) | Ordinary and dependent equality squares. |
| 14 | [EqCube.v](EqCube.v) | Ordinary and dependent equality cubes and their fillers. |
| 15 | [Logic.v](Logic.v) | Bundled propositions, logical equivalences, classical principles and their relationships. |
| 16 | [Set.v](Set.v) | The predicate that a type is a set. |
| 17 | [NaturalNumber.v](NaturalNumber.v) | Natural arithmetic, order and binary numeral syntax. |
| 18 | [Relation.v](Relation.v) | Binary relations, witnessed pairs `rel_pair`, endorelation arrows `rel_hom`, the bundled equality relation `Relation.Eq`, and laws of endorelations. |
| 19 | [FreeEqGrpd.v](FreeEqGrpd.v) | Free equality groupoids, graph and relation presentations. Loads [graph elimination tactics](../Infra/Core/FreeEqGrpdTactics.v) after their rules exist. |
| 20 | [Higher.v](../HIT/Higher.v) | `Higher Inductive` and its preview, using the [Elpi translator](../HIT/Translation.v) and the free groupoid. |
| 21 | [HigherInductives.v](HigherInductives.v) | [Standard presentations](../HIT/Standard.v) of the interval, circle, suspension, coequalizer and pushout. Use `Circle.base` and `Circle.loop`. |
| 22 | [TypeSequence.v](TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 23 | [PropositionalTruncation.v](PropositionalTruncation.v) | Propositional reflection by a sequential colimit. |
| 24 | [SmallImage.v](SmallImage.v) | Small images and their factorization. |
| 25 | [Truncation.v](Truncation.v) | Truncation levels and set reflection. |
| 26 | [Quotient.v](Quotient.v) | Set quotients of relations and descent. |
| 27 | [RelationalComposition.v](RelationalComposition.v) | Relation composition, images and quotient factorization. |
| 28 | [Foundation.v](../Foundation.v) | The public import for ordinary mathematics, including all preceding facilities. |

The OCaml plugins and Ltac2 implementation compile independently. Predicate generation needs the dependent pair and unit from `BasicTypes`. Trocq compiles against the prefix through `Equivalence`, then the bridge exports the backend with HoTTM’s equality notation. The higher inductive frontend loads its translator once the graph eliminators exist. These build boundaries require no additional imports in mathematical files.
