# Categorical equality and base change

A quiver admits two presentations. `QuiverM` stores a total arrow type with domain and codomain maps. `QuiverH`, written `Quiver` for short, stores a family of hom-types indexed by two objects.

```text
QuiverM      ── index_quiver ──→ QuiverH
QuiverM      ←─ unindex_quiver ─ QuiverH
```

For `G : QuiverH`, `index_unindex_hom G a b` recovers the hom-type at `a,b` after forming and indexing the total quiver. An indexed arrow in this presentation includes the equalities of its endpoints with `a,b`. For `D : QuiverM`, `unindex_index_arrow D` recovers its original arrow type after indexing and taking the total space. Both comparisons are quasi-invertible even when the object type has higher equalities. If the object universe fits in the arrow universe, univalence also identifies the two bundled presentations up to equivalence. Otherwise the comparisons use a common upper universe. [Quiver constructions](../Foundation/Quiver.v) · [Presentation equivalence](../Foundation/Equivalence.v)

For a map `u : B → G` the induced indexed quiver has objects `B` and homs `QuiverH.Hom G (u x) (u y)`. The morphism `induce_quiver_morphism G u` acts by `u` on objects and by identity on these homs. Giving a morphism to the induced quiver amounts to giving an object map into `B` and an arrow action over its composite with `u`. This is the mapping property of `morphism_into_induced_quiver`. [Induced quivers](../Foundation/Quiver.v)

## Categories, size and sethood

In `Category@{o h}` and `Groupoid@{o h}`, objects live in universe $o$ and hom-types in universe $h$. Either type may have higher equalities. Relative to a universe $U$, a category is **locally $U$-small** if each hom-type is equivalent to a type in $U$. A **$U$-small** presentation also has an object type equivalent to a type in $U$, so its total type of arrows is $U$-small. In ordinary category theory the homs of a locally small category are sets. In HoTTM this adds the separate condition `is_set` on each hom-type. For ordinary hom-sets, categorical univalence asks that the canonical map from object equality to isomorphism be an equivalence. Further unit, associativity and functor coherence each have their own hypotheses. [Categories and groupoids](../Foundation/Categories.v) · [Riehl, *Category Theory in Context*, §1.1](https://emilyriehl.github.io/files/context.pdf#page=27)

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
| `EqGrpd A`, `equality_functor f` | Equality, composition and inversion in any type. The arrow map of a function is `ap f`. |
| `DependentEqualitySquare`, `DependentEqualityCube` | Equality between composite lifts and between routes of lifted faces over their prescribed base cells. The transport coordinates specialize to ordinary squares and cubes in a constant diagram. |

In the equality groupoid of any type, these cell types give `EqualitySquare` and `EqualityCube`. Use the named elimination rules, including `EqualitySquare_rect` and `EqualityCube_rect`, for dependent motives. They compute on reflexive diagrams. Code that matched directly on the former inductive constructors can use the corresponding elimination rule. [Equality squares](../Foundation/EqualitySquare.v) · [Equality cubes](../Foundation/EqualityCube.v) · [Computation regressions](../Tests/Integration/IdentityAndTruncation.v)

## From an arbitrary map to dependent equality

For $u=(x,\alpha)$ and $v=(y,\beta)$ in the fibres of $f:E\to A$ and $p:a=b$, equality after transport is equivalent to specifying $q:x=y$ and
$\operatorname{ap}(f,q)\cdot\beta=\alpha\cdot p$. Composition $p\cdot q$ traverses $p$ first. The map and its inverse follow by equality elimination. For reflexive endpoint comparisons this gives the fibre of $\operatorname{ap}(f)$. [Arbitrary-fibre comparison](../Foundation/EqualityAlgebra.v)

For the projection $\pi:\sum_a P(a)\to A$, a lift of $p$ from $(a,s)$ to $(b,t)$ has the small coordinate $\operatorname{transport}(P,p,s)=t$. Decomposing an equality of pairs into its projected equality and its lift, then applying this coordinate equivalence, gives `sigma_eq_equiv`. The univalent identification is `sigma_eq_type`. The maps and their reflexivity computation remain available separately. The comparison `DependentEqualitySquare.projection_lifts` identifies the small square with the fibre of the actual square map. [Projection lifts](../Foundation/EqualityAlgebra.v) · [Sigma equality](../Foundation/Equivalence.v) · [Dependent squares](../Foundation/EqualitySquare.v)

## Finite coherence and open questions

Fixing the four lateral faces of a cube in a groupoid gives an equivalence between the types of opposite faces. Subdivision compares transport across the outer frame with transport across its two pieces. A proposition-valued outer face supplies this comparison. `CategoryCoherence` records the triangle and pentagon separately. [Cell algebra](../Foundation/GroupoidAlgebra.v) · [Face transport and pasting](../Foundation/CubePasting.v) · [Equality cubes](../Foundation/EqualityCube.v)

`FunctorCoherence` governs the units and associator of lifts, and `InverseCoherence` governs the inverse laws. An iso-comma morphism also carries a naturality square. The laws must compare those square witnesses over the component laws. The projections have a natural comparison. For equality groupoids, `equality_pullback_quiver` identifies the resulting quiver with the equality quiver of the pullback of types. [Iso-comma constructions](../Foundation/IsoComma.v) · [Lifting laws](../Foundation/DiagramLifts.v)

Three questions remain open in this development.

| Question | Established result |
| --- | --- |
| Can general groupoid subdivision be derived uniformly from the triangle and pentagon? | `CubeBoundary.paste_i`, `paste_j` and `paste_k` take an explicit comparison for the outer frame. Equality groupoids supply it in all three directions. |
| Which higher coherence suffices to construct the iso-comma groupoid uniformly? | `IsoComma.groupoid_from_cells` takes `UnitAndAssociativityLaws` and `InverseLaws`. Set-valued target homs give one sufficient case. |
| Does the cone correspondence extend to a bicategorical universal property? | `IsoCommaFunctor.universal` identifies the type of functors into the constructed category with the type of functor cones. A mapping-category equivalence on natural transformations remains to be proved. |

The two-element group under addition modulo two supplies a diagram whose arrows are group elements. The regression constructs a lifted cube over twelve prescribed arrows and six square lifts. In the iso-comma quiver the identity and the flip label unequal objects joined by a morphism. A separate example instantiates the equality groupoid at the universe of types. [Checked examples](../Tests/Integration/CategoricalAlgebra.v)

The foundations implement these topics in one cumulative order. Diagram algebra and base change are conceptually parallel. The ordinary categorical pullback represents compatible pairs of maps with set-valued homs. The internal pullback used here retains a chosen equality. [Foundation order](../Foundation/Dependencies.md) · [Stacks Project, fibre products](https://stacks.math.columbia.edu/tag/001U) · [Stacks Project, 2-fibre products](https://stacks.math.columbia.edu/tag/003O) · [nLab, homotopy pullback](https://ncatlab.org/nlab/show/homotopy+pullback)
