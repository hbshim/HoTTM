# Foundational dependency order

Each file exports the preceding row. Importing a row makes every earlier row available. For example, `Relation` already includes `Logic`.

| Order | File | Mathematics and infrastructure first available |
| ---: | --- | --- |
| 1 | [Notations.v](Notations.v) | Binders, functions and reserved mathematical notation. |
| 2 | [BasicTypes.v](BasicTypes.v) | Dependent sums, coproducts, empty and unit types, booleans, natural and finite types. Ltac2 is the default proof language. `Prod Inductive` and the three standalone `Derive` commands become available. |
| 3 | [Equality.v](Equality.v) | Synthetic equality, its eliminators, composition, inversion, transport and lifts. Equality tactics, including `eq_elim`, are available inside this file. |
| 4 | [Homotopy.v](Homotopy.v) | Pointwise equality, inverses, split maps, and contractibility. Structure-construction tactics. |
| 5 | [Equivalence.v](Equivalence.v) | Equivalences, univalence and function extensionality. Equivalence tactics. Last mathematical prerequisite for building Trocq. |
| 6 | [EqSquare.v](EqSquare.v) | Equality squares, dependent squares and their elementary operations. |
| 7 | [EqCube.v](EqCube.v) | Equality cubes and dependent cubes with specified square faces. |
| 8 | [CubicalPaths.v](CubicalPaths.v) | Public import for the cumulative square and cube calculus. |
| 9 | [Logic.v](Logic.v) | Propositions, decidability, classical principles and logical equivalences. Trocq, its univalence bridge, and logic tactics. |
| 10 | [Set.v](Set.v) | The predicate that a type is a set. |
| 11 | [NaturalNumber.v](NaturalNumber.v) | Arithmetic, order and numeral interpretation for natural numbers. |
| 12 | [Relation.v](Relation.v) | Relations, bundled conditions and their witnesses, symmetry, transitivity and equivalence relations. |
| 13 | [FreeEqGrpd.v](FreeEqGrpd.v) | Graphs, their freely generated equality groupoids, and relation presentations. Graph elimination tactics. |
| 14 | [TypeSequence.v](TypeSequence.v) | Sequential colimits, their cocone, elimination and computation. |
| 15 | [PropositionalTruncation.v](PropositionalTruncation.v) | Propositional reflection constructed from a type sequence, with its elimination and computation rules. |
| 16 | [SmallImage.v](SmallImage.v) | Small images and their factorization. |
| 17 | [Truncation.v](Truncation.v) | Truncation levels, set reflection, and universal properties. |
| 18 | [Quotient.v](Quotient.v) | Set quotients of relations, elimination and computation on representatives. |
| 19 | [RelationalComposition.v](RelationalComposition.v) | Composition of proposition-valued relations, images and quotient factorization. |
| 20 | [HigherInductives.v](HigherInductives.v) | The `Higher Inductive` command and the standard interval, circle, suspension, coequalizer and pushout. |

The predicate plugin links against Rocq’s vernacular API. When a completion needs several fields it uses `Sig.Sig`, and when it needs none it uses `One.One` at `Set`. Both are defined in `BasicTypes`, which loads the plugin once. The optional `HoTTM.Infra.Predicates` entry point also requires that file.

The extra imports supply infrastructure. `Equality` loads the independent tactic library. `Logic` exports the Trocq backend, the HoTTM bridge and its supporting datatypes. Its import filter preserves HoTTM’s equality notation. `NaturalNumber` uses the numeral libraries and spells out `HoTTM.Foundation.Set` because `Set` is a Rocq keyword. `FreeEqGrpd` exports graph tactics after defining their mathematical interface. At the last row, `HoTTM.HIT.Standard` supplies the command and examples. For the command alone, `HoTTM.HIT.Higher` can also be imported directly after `FreeEqGrpd`.
