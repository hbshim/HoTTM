# Categorical equality and base change

A type-valued relation on an object type gives a graph with fixed-endpoint arrows. Taking the total space gives the arrow type of a graph with domain and codomain maps. In the other direction an arrow over $(a,b)$ carries an equality for each endpoint. Both round trips are equivalences, even for higher object types. The **bundled** presentations are equivalent by univalence whenever the object universe fits in the arrow universe. Otherwise forming the total space can raise the arrow universe, and both round trips are available in a common upper universe. [Graphs](../Foundation/Graphs.v) · [Graph presentation equivalence](../Foundation/Equivalence.v)

| Construction | Mathematical content |
| --- | --- |
| `Category`, `Groupoid`, `Functor` | Type-valued homs, composition with specified units and associator, inverses for groupoids, and preservation of composition and identities for functors. |
| `opposite_category`, `opposite_groupoid`, `opposite_functor` | Reverse arrows and composition together. Precomposition with a groupoid arrow and postcomposition with its opposite have the same inverse construction. |
| `graph_reindex`, `reindex_category` | Pull the hom-family back along any map of object types. The domain of the map carries no preceding categorical structure. |
| `Cell.square C f g h k` | A witness $h\circ f=k\circ g$. Whiskering and two pasting operations use associators. Invertible arrows permit reflection and cancellation. |
| `Cell.cube` | Equality between the routes $123,213,231,321$ and $123,132,312,321$. Each triple is bracketed $h\circ(g\circ f)$. A coherent functor acts on all six faces and their comparison by `CubeImage.map`. |
| `Pullback.object f u` | A triple $(y,x,p)$ with $p:u(y)=f(x)$. Its mapping property retains the comparison on each point. Its fibre above $y$ is the fibre of $f$ above $u(y)$. |
| `Lift.arrow F p` | The fibre of $F_1$ over $p$, with endpoints fixed upstairs. Every arrow decomposes into its image and its lift. Reindexing this family requires only a map into the base hom-type. |
| `IsoComma.graph F U` | Objects carry an arrow $U(h)\to F(e)$. Morphisms carry two component arrows and a naturality square. |
| `DiagramLift.square`, `DiagramLift.cube` | Fibres with prescribed boundaries. In dimension three the two endpoints are routes of three lifted faces each. |
| `EqGrpd A`, `equality_functor f` | Equality, composition and inversion in any type. The arrow map of a function is `ap f`. |
| `DepEqSq`, `DepEqCube` | Equality between composite lifts and between routes of lifted faces over their prescribed base cells. The transport coordinates specialize to ordinary squares and cubes in a constant diagram. |

## From an arbitrary map to dependent equality

For $u=(x,\alpha)$ and $v=(y,\beta)$ in the fibres of $f:E\to A$ and $p:a=b$, equality after transport is equivalent to specifying $q:x=y$ and
$\operatorname{ap}(f,q)\cdot\beta=\alpha\cdot p$. Composition $p\cdot q$ traverses $p$ first. The map and its inverse follow by equality elimination. For reflexive endpoint comparisons this gives the fibre of $\operatorname{ap}(f)$. [Arbitrary-fibre comparison](../Foundation/EqualityAlgebra.v)

For the projection $\pi:\sum_a P(a)\to A$, a lift of $p$ from $(a,s)$ to $(b,t)$ has the small coordinate $\operatorname{transport}(P,p,s)=t$. Decomposing an equality of pairs into its projected equality and its lift, then applying this coordinate equivalence, gives `equiv_sig_eq`. The univalent identification is `sig_eq`. The maps and their reflexivity computation remain available separately. The comparison `DepEqSq.projection_lifts` identifies the small square with the fibre of the actual square map. [Projection lifts](../Foundation/EqualityAlgebra.v) · [Sigma equality](../Foundation/Equivalence.v) · [Dependent squares](../Foundation/EqSquare.v)

## Finite coherence

A cube retains the equality of its two face routes. Fixing four lateral faces in a groupoid gives an equivalence between the types of opposite faces. To paste two cubes, compare transport across the composite lateral frame with two successive face transports. The three equality-groupoid subdivision theorems supply these comparisons for every type. A proposition-valued outer face also supplies such a comparison. The triangle and pentagon are separately available as `CategoryCoherence`. The current construction of generic pasting takes the subdivision comparison explicitly. [Cell algebra](../Foundation/GroupoidAlgebra.v) · [Face transport and pasting](../Foundation/CubePasting.v) · [Equality cubes](../Foundation/EqCube.v)

`FunctorCoherence` controls the two units and associator of lifts. `InverseCoherence` controls the inverse equations. For iso-comma groupoids, `UnitAssoc` and `InverseLaws` compare the naturality-square witnesses over the specified component laws. A set-valued target hom supplies these comparisons. `IsoCommaCone.universal` describes graph maps into the comma graph. `IsoCommaFunctor.universal` includes the identity and composition witnesses. The two projections have a natural comparison, and `equality_pullback_graph` identifies the homs of the equality-groupoid construction with equalities in the pullback of types. A bicategorical mapping property up to invertible natural transformations would require a category of cones and its own coherence proof. [Iso-comma constructions](../Foundation/IsoComma.v) · [Lifting laws](../Foundation/DiagramLifts.v)

Existence of a lift for every arrow, or of a cartesian lift, is additional structure on a functor. [Stacks Project, fibred categories](https://stacks.math.columbia.edu/tag/02XJ) · [Categories fibred in groupoids](https://stacks.math.columbia.edu/tag/003S)

The two-element group under addition modulo two supplies a diagram whose arrows are group elements. In its iso-comma graph the identity and the flip label unequal objects, and a morphism connects them. [Checked examples](../Tests/Integration/CategoricalAlgebra.v)

The foundations implement these topics in one cumulative order. Diagram algebra and base change are conceptually parallel. The ordinary categorical pullback represents compatible pairs of maps with set-valued homs. The internal pullback used here retains a chosen equality. [Foundation order](../Foundation/Dependencies.md) · [Stacks Project, fibre products](https://stacks.math.columbia.edu/tag/001U) · [Stacks Project, 2-fibre products](https://stacks.math.columbia.edu/tag/003O) · [nLab, wild category](https://ncatlab.org/nlab/show/wild+category) · [nLab, homotopy pullback](https://ncatlab.org/nlab/show/homotopy+pullback)
