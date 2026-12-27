# Categorical equality and base change

A quiver admits two presentations. `QuiverM` stores a total arrow type with domain and codomain maps. `QuiverH`, written `Quiver` for short, stores a family of hom-types indexed by two objects.

```text
QuiverM      ── index_quiver ──→ QuiverH
QuiverM      ←─ unindex_quiver ─ QuiverH
```

For `G : QuiverH`, `index_unindex_hom G a b` recovers the hom-type at `a,b` after forming and indexing the total quiver. An indexed arrow in this presentation includes the equalities of its endpoints with `a,b`. For `D : QuiverM`, `unindex_index_arrow D` recovers its original arrow type after indexing and taking the total space. Both comparisons are quasi-invertible even when the object type has higher equalities. If the object universe fits in the arrow universe, univalence also identifies the two bundled presentations up to equivalence. Otherwise the comparisons use a common upper universe. [Quiver constructions](../Foundation/Quiver.v) · [Presentation equivalence](../Foundation/Equivalence.v)

For a map `u : B → G` the induced indexed quiver has objects `B` and homs `QuiverH.Hom G (u x) (u y)`. The morphism `induce_quiver_morphism G u` acts by `u` on objects and by identity on these homs. Giving a morphism to the induced quiver amounts to giving an object map into `B` and an arrow action over its composite with `u`. This is the mapping property of `morphism_into_induced_quiver`. [Induced quivers](../Foundation/Quiver.v)

## Categories, size and sethood

In `Category@{o h}` and `Groupoid@{o h}`, objects live in universe $o$ and hom-types in universe $h$. Either type may have higher equalities. Relative to a universe $U$, a category is **locally $U$-small** if each hom-type is equivalent to a type in $U$. A **$U$-small** presentation also has an object type equivalent to a type in $U$, so its total type of arrows is $U$-small. In ordinary category theory the homs of a locally small category are sets. In HoTTM this adds the separate condition `is_set` on each hom-type. For ordinary hom-sets, categorical univalence asks that the canonical map from object equality to isomorphism be an equivalence. Further unit, associativity and functor coherence each have their own hypotheses. [Categories](../Foundation/Category.v) · [Groupoids](../Foundation/Groupoid.v) · [Hom-sets](../Foundation/Set.v) · [Riehl, *Category Theory in Context*, §1.1](https://emilyriehl.github.io/files/context.pdf#page=27)

| Construction | Mathematical content |
| --- | --- |
| `Category`, `Groupoid`, `Functor` | Type-valued homs, composition with specified units and associator, inverses for groupoids, and preservation of composition and identities for functors. |
| `opposite_category`, `opposite_groupoid`, `opposite_functor` | Reverse arrows and composition together. Precomposition with a groupoid arrow and postcomposition with its opposite have the same inverse construction. |
| `induce_quiver`, `induce_category` | Pull the hom-family back along any map of object types. The domain of the map carries no preceding categorical structure. |
| `Cell.square C f g h k` | A witness $h\circ f=k\circ g$. Whiskering and two pasting operations use associators. Invertible arrows permit reflection and cancellation. |
| `Cell.cube` | Equality between the routes $123,213,231,321$ and $123,132,312,321$. Each triple is bracketed $h\circ(g\circ f)$. A coherent functor acts on all six faces and their comparison by `CubeImage.map`. |
| `Pullback.object f u` | A triple $(y,x,p)$ with $p:u(y)=f(x)$. Its mapping property retains the comparison on each point. Its fibre above $y$ is the fibre of $f$ above $u(y)$. |
| `Lift.arrow F p` | The fibre of $F_1$ over $p$, with endpoints fixed upstairs. Every arrow decomposes into its image and its lift. Reindexing this family requires only a map into the base hom-type. |
| `IsoComma.quiver F U` | Objects carry an arrow $U(h)\to F(e)$. Morphisms carry two component arrows and a naturality square. |
| `DiagramLift.square`, `DiagramLift.cube` | Fibres with prescribed boundaries. In dimension three the two endpoints are routes of three lifted faces each. |
| `EqualityQuiver A` (`EqQvr A`) | Objects are elements of `A`. The hom from `x` to `y` is `x = y`. |
| `EqualityCategory A` (`EqCat A`) | Identities are reflexivity and composition is concatenation. |
| `EqualityGroupoid A` (`EqGrpd A`) | Inversion reverses equalities. Forgetting inverses gives `EqualityCategory A` and forgetting composition and identities gives `EqualityQuiver A`, both by computation. |
| `equality_functor f` | A function `f` acts on objects by `f` and on arrows by `ap f`. |
| `DependentEqualitySquare`, `DependentEqualityCube` | Equality between composite lifts and between routes of lifted faces over their prescribed base cells. The transport coordinates specialize to ordinary squares and cubes in a constant diagram. |

In the equality groupoid of any type, these cell types give `EqualitySquare` and `EqualityCube`. Use the named elimination rules, including `EqualitySquare_rect` and `EqualityCube_rect`, for dependent motives. They compute on reflexive diagrams. Code that matched directly on the former inductive constructors can use the corresponding elimination rule. [Equality squares](../Foundation/EqualitySquare.v) · [Equality cubes](../Foundation/EqualityCube.v) · [Computation regressions](../Tests/Integration/IdentityAndTruncation.v)

## Choosing an import

Use `From HoTTM Require Import Foundation.` for the complete development. Smaller clients can import `Category` or `Groupoid` from `HoTTM.Foundation`. Each stage exports the preceding one. These are the first stages supplying the indicated constructions.

| Stage | Constructions and prerequisites |
| --- | --- |
| [PointwiseEquality](../Foundation/PointwiseEquality.v) and [Quiver](../Foundation/Quiver.v) | `Fiber` and `Pullback` use maps, transport and quasi-inverses. `Lift.arrow` takes the fibre of the arrow map of a quiver morphism. The image of an arrow gives `canonical_lift`. |
| [Category](../Foundation/Category.v) | `Isomorphism` specifies an inverse for a chosen arrow. Squares, their transpose and pasting, `CubeImage`, natural transformations and `Lift.identity` and `Lift.compose` need no inversion of arbitrary arrows. The predicate on maps underlying `categorically_univalent` and `fully_faithful` is already in Homotopy. `CategoryEquivalence` stores representatives. |
| [Groupoid](../Foundation/Groupoid.v) | `Cell.reflect_vertical` and `Cell.reflect_horizontal` invert boundary arrows. `Lift.inverse` uses preservation of inverses. In `IsoComma.object` a comparison arrow is invertible because its target category is a groupoid. The unit and associativity comparisons suffice for `category_from_cells`. The groupoid construction also needs inverse comparisons. |
| [EqualityAlgebra](../Foundation/EqualityAlgebra.v) and [DependentEquality](../Foundation/DependentEquality.v) | `EqGrpd` gives the equality specialization. `FiberSquare.over` proves the relative inverse laws. `ProjectionLift` supplies the coordinates for `DisplayedComposition` and `DisplayedCell`. The projection example and the laws in `LiftLaw` use `Sig.lift_concat` and `Sig.lift`, respectively. |
| [Equivalence](../Foundation/Equivalence.v) and [TrocqBridge](../Infra/TrocqBridge.v) | Bundled equivalences give `object_eq_equiv_iso`, `DisplayedCell.cube_coordinate` and the square coordinates used by `DiagramLift.cube`. Function extensionality gives the cone correspondences and univalence identifies the equality pullback quiver. The bridge registers `pullback_cones_equiv` when constructing `pullback_cones`. |
| [Logic](../Foundation/Logic.v), [Set](../Foundation/Set.v) and [PropositionalTruncation](../Foundation/PropositionalTruncation.v) | Propositionality of contractibility gives `terminal_objects_form_prop`. Hom-sets give extensionality, the functor category and natural isomorphisms. Truncating the type of representatives gives `essentially_surjective`. |

The delimiters `%Quiver`, `%cat` and `%grpd` select quiver morphisms, category arrows and groupoid arrows. For example, `(id C x)%cat` is an identity arrow and `(id C)%function` is the identity function on objects. A local opening such as `Local Open Scope category_scope.` selects the shared composition notation for a section. When the same arrow can be read in a category and its opposite, use `Category.compose C` to specify the direction.

The structures retain their owner-qualified names, including `Category.compose` and `Groupoid.inverse`. In full paths the file and structure each contribute a component, as in `HoTTM.Foundation.Category.Category.compose`. The successive `Lift`, `Cell`, `DisplayedCell`, `IsoCommaCone` and `IsoCommaFunctor` modules export the earlier operations. The old parent predicates `quiver_pred` and `quiver_morphism_pred` had already disappeared with flattening. For a fixed quiver `Q` use `Category.Hom_pred (QuiverH.Obj Q) (QuiverH.Hom Q)`. For a morphism `m` use `functor_laws m`, which applies `Functor.map1_pred` to its two maps. Use the [declaration migration table](declaration-renames.tsv) for the exact paths of individual constants and generated projections.

## From an arbitrary map to dependent equality

For $u=(x,\alpha)$ and $v=(y,\beta)$ in the fibres of $f:E\to A$ and $p:a=b$, equality after transport is equivalent to specifying $q:x=y$ and
$\operatorname{ap}(f,q)\cdot\beta=\alpha\cdot p$. Composition $p\cdot q$ traverses $p$ first. The map and its inverse follow by equality elimination. For reflexive endpoint comparisons this gives the fibre of $\operatorname{ap}(f)$. [Arbitrary-fibre comparison](../Foundation/EqualityAlgebra.v)

For the projection $\pi:\sum_a P(a)\to A$, a lift of $p$ from $(a,s)$ to $(b,t)$ has the small coordinate $\operatorname{transport}(P,p,s)=t$. Decomposing an equality of pairs into its projected equality and its lift, then applying this coordinate equivalence, gives `sigma_eq_equiv`. The univalent identification is `sigma_eq_type`. The maps and their reflexivity computation remain available separately. The comparison `DependentEqualitySquare.projection_lifts` identifies the small square with the fibre of the actual square map. [Projection lifts](../Foundation/EqualityAlgebra.v) · [Sigma equality](../Foundation/Equivalence.v) · [Dependent squares](../Foundation/EqualitySquare.v)

## Finite coherence and open questions

Fixing the four lateral faces of a cube in a groupoid gives an equivalence between the types of opposite faces. Subdivision compares transport across the outer frame with transport across its two pieces. A proposition-valued outer face supplies this comparison. `CategoryCoherence` records the triangle and pentagon separately. [Cell algebra](../Foundation/Category.v) · [Face transport and pasting](../Foundation/CubePasting.v) · [Equality cubes](../Foundation/EqualityCube.v)

`FunctorCoherence` governs the units and associator of lifts, and `InverseCoherence` governs the inverse laws. An iso-comma morphism also carries a naturality square. The laws must compare those square witnesses over the component laws. The projections have a natural comparison. For equality groupoids, `equality_pullback_quiver` identifies the resulting quiver with the equality quiver of the pullback of types. [Iso-comma groupoids](../Foundation/Groupoid.v) · [Lifting laws](../Foundation/DependentEquality.v) · [Cone and diagram equivalences](../Foundation/Equivalence.v)

Three questions remain open in this development.

| Question | Established result |
| --- | --- |
| Can general groupoid subdivision be derived uniformly from the triangle and pentagon? | `CubeBoundary.paste_i`, `paste_j` and `paste_k` take an explicit comparison for the outer frame. Equality groupoids supply it in all three directions. |
| Which higher coherence suffices to construct the iso-comma groupoid uniformly? | `IsoComma.groupoid_from_cells` takes `UnitAndAssociativityLaws` and `InverseLaws`. Set-valued target homs give one sufficient case. |
| Does the cone correspondence extend to a bicategorical universal property? | `IsoCommaFunctor.universal` identifies the type of functors into the constructed category with the type of functor cones. A mapping-category equivalence on natural transformations remains to be proved. |

The two-element group under addition modulo two supplies a diagram whose arrows are group elements. The regression constructs a lifted cube over twelve prescribed arrows and six square lifts. In the iso-comma quiver the identity and the flip label unequal objects joined by a morphism. A separate example instantiates the equality groupoid at the universe of types. [Checked examples](../Tests/Integration/CategoricalAlgebra.v)

The foundations implement these topics in one cumulative order. Diagram algebra and base change are conceptually parallel. The ordinary categorical pullback represents compatible pairs of maps with set-valued homs. The internal pullback used here retains a chosen equality. [Foundation order](../Foundation/Dependencies.md) · [Stacks Project, fibre products](https://stacks.math.columbia.edu/tag/001U) · [Stacks Project, 2-fibre products](https://stacks.math.columbia.edu/tag/003O) · [nLab, homotopy pullback](https://ncatlab.org/nlab/show/homotopy+pullback)
