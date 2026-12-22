# Mathematical names

Use an explicitly exported short name when it resolves to the intended declaration. For example, after `Export Sig (Sig)`, write `Sig A B`. Keep owner-qualified fields such as `Sig.pr1`, unexported names such as `Fiber.Fiber`, and qualifications needed for shadowing or a restricted import. Use canonical paths for registry entries, generated references and checks of declaration identity.

Use the mathematical object and the type of the result to choose a name. Read a qualified name with its owner. For example, `HProp.witness` proves that the carrier is a proposition, and `ContractibleType.contraction` contracts the carrier to its chosen center.

| Construction | Convention | Examples |
| --- | --- | --- |
| Bundled object or namespace | PascalCase. Conventional names for type constructors also use this form. | `HProp`, `ContractibleType`, `IrreflexiveRelation`, `RelatedPair`, `Fin` |
| Ordinary operation, hypothesis or theorem | Lowercase snake case. Keep established short mathematical names. | `transport`, `ap`, `ua`, `refl`, `lem_is_prop` |
| Projection | Name its role within the owning structure. | `HProp.carrier`, `QuiverH.Obj`, `QuiverM.Mor`, `Bundle.total`, `Bundle.projection`, `Fiber.point` |
| Map and inverse | `map` for a stored forward map, `inverse` for its inverse function. Name the laws separately. | `Equiv.map`, `Equiv.inverse`, `Equiv.unit`, `Equiv.counit`, `GroupHom.map` |
| Fixed law and bundled result | Use nouns for implications between laws, adjectives for properties of objects. A conversion of bundles names its source and target. | `symmetry_and_transitivity_imply_quasi_reflexivity`, `incomparability_is_symmetric`, `reflexive_relation_to_quasi_reflexive_relation` |
| Mathematical comparison | `eq` for a synthetic equality, `equiv` for a specified equivalence, `iff` for maps in both directions. | `residue_eq_fin`, `residue_fin_equiv`, `coreflexivity_iff_symmetry_and_antisymmetry` |
| Proof of a property | `_is_prop` and `_is_set` assert a property of a specified type. A construction returning an inhabitant of `HProp` can end in `_prop`. | `prop_valued_pi_is_prop`, `sigma_prop`, `propositionality_prop` |

A `QuasiInverse f` supplies inverse data for a **fixed** map. Its inverse function is `@QuasiInverse.inverse _ _ f q`. A `QuasiInvertibleMap A B` stores both maps. A `DenseRelation` supplies a midpoint for each edge, and a `MerelyDenseRelation` asserts the propositional truncation of that choice for each edge. Keep distinctions of this kind in names even when the two formulations can be identified under an additional hypothesis.

Ask which data the reader has already supplied. A `Topology X` gives a topology on a fixed carrier, while a `TopologicalSpace` includes its carrier. For a fixed topology `T`, [`InteriorOn T`](general-topology.md) supplies an operation with the neighborhood characterization. In [`PointedBundle B b`](../Mathematics/FamiliesAndBundles.v), the chosen point lies over `b` by `point_over : projection point = b`.

For a supplied commutative ring `R`, [`IntegralDomainStructure R` and `UniqueFactorizationDomainStructure R`](../FundamentalTheoremOfArithmetic.v) and [`FieldStructure R`](../FermatLittleTheorem.v) give further structure on that ring. A [single flattened parent](ProdInductive.md#when-a-fixed-parent-structure-is-generated) can give a generated name such as `CategoryStructure G`. Choose names case by case. A conventional name such as `QuasiInverse f` already makes the role of the argument clear.

Use `witness` for a single defining condition unless its mathematical role supplies a more informative name. The nonfinal fields of a `Prod Inductive` generate `field_pred`. The last generates `pred`, which includes completion data when independent fields remain. Rocq’s `Build_S`, `S_rect`, `S_rec`, `S_ind` and `S_sind` follow constructor and elimination conventions. Inside a mathematical namespace use short names such as `TypeSequence.rect` and `TypeSequence.rec_beta_cocone`. Generated higher-inductive rules use the generator’s dimension and constructor indices. [Generated predicates](derive-predicates.md) · [Higher inductives](higher-inductives.md)

Use `QuiverM` for a total arrow type with endpoint maps and `QuiverH` for its presentation by a hom-family. The shorthand `Quiver` denotes `QuiverH`, which owns `QuiverH.Obj`, `QuiverH.Hom` and `QuiverH.literal`. Use `index_quiver` and `unindex_quiver` for the two constructions. Name their comparisons for the data recovered, `index_unindex_hom` and `unindex_index_arrow`. An object map induces an indexed quiver and its canonical quiver morphism. The identity, composition and laws for morphisms belong to `QuiverMorphism`. [Quiver terminology and constructions](categorical-equality.md)

Use `function_relation f x y` for the equality `f x = y`, and `FunctionGraph f` for its total space. The total graph specializes `RelatedPair` and uses its projections. Write `RelatedPair.literal {| dom := x; cod := y; witness := p |}` to specify the owner once. Use `RelatedPair R` for endpoints and a witness of `R : Relation A B`. For `R : EndoRelation A`, use `EndoRelatedPair R` for the whole arrow and `EndoRelatedPair.pred R x y` for its witness type at the specified endpoints. [Related pairs](../Foundation/Quiver.v)

Use the full names `EqualitySquare` and `EqualityCube` for the types of equality diagrams and their mathematical namespaces. The source files and the elimination rules use those same names. The corresponding dependent types are `DependentEqualitySquare` and `DependentEqualityCube`.

Conventional abbreviations include `LEM`, `DNE` and `EqGrpd`. Trocq’s `ParamMN` and `MapN` hierarchy, generated translation names and upstream public registration interfaces retain the spellings used by its translation machinery and reference examples. Names quoted from conventional sources also keep their original spelling. For existing notes and programmatic references, the migration table gives the former and current fully qualified names. [Declaration migration table](declaration-renames.tsv)

Ordinary mathematical developments import `From HoTTM Require Import Foundation.`. The equivalence declarations belong to `HoTTM.Foundation.Equivalence`. The migration table links names from the former root module to those declarations.
