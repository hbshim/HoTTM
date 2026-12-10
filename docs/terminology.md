# Mathematical terminology

HoTTM reads equality and dependent families in the internal language of homotopy type theory. The mathematical question determines the vocabulary. For example, a cocone leg is a map out of a stage, its compatibility is an equality, and the colimit is characterized by what maps out of it. Calling all three “gluing” would obscure what a proof has to supply.

## From a HoTTM name to familiar terminology

| HoTTM name | Conventional lookup |
| --- | --- |
| `ap`, `apd`, `transport` | [Action on paths, dependent action, substitution](#elementary-equality) |
| `coeq`, `coequalizer_eq_cocone`, `pushout_eq_cocone` | [Coequalizer and homotopy pushout constructors](#colimits-limits-and-quotients) |
| `DepEqSq`, `DepEqCube` | [Dependent path square and cube](#dependent-and-higher-equalities) |
| `eq`, `refl`, `Eq.concat`, `Eq.inv` | [Identity type, constant path, concatenation and reversal](#elementary-equality) |
| `eq_rect`, `eq_dom_rect`, `eq_cod_rect` | [Path induction and the two based forms](#elementary-equality) |
| `EqSq`, `EqCube` | [Path square, cube and boundary](#dependent-and-higher-equalities) |
| `Equiv`, `idtoequiv`, `ua` | [Equivalence and univalence](#equality-equivalence-and-transfer) |
| `FreeEqGrpd`, `FreeEqGrpd.obj`, `FreeEqGrpd.mor`, `FreeEqGrpdRel` | [Graph quotient, point and path constructors](#graphs-and-realizations) |
| `funext`, `funext_equiv`, `happly` | [Function extensionality and homotopy](#equality-equivalence-and-transfer) |
| `PropTrunc`, `SetTrunc`, `SetQuotient`, `quotient_eq_cocone` | [Truncation and set quotient](#colimits-limits-and-quotients) |
| `Sequential.colimit`, `incl`, `eq_cocone`, `sequential_maps_equiv` | [Sequential colimit, point constructor and glue](#colimits-limits-and-quotients) |
| `Sig.lift`, `equiv_sig_eq`, `sig_eq` | [Dependent path, identity of dependent pairs](#dependent-and-higher-equalities) |
| `trocq_path`, `Univalence Theorem` | [Proof transfer along an identification](#equality-equivalence-and-transfer) |

## Elementary equality

| Conventional terminology | HoTTM and mathematical meaning | Relationship and source |
| --- | --- | --- |
| Identity type, path space, `paths`, reflexivity | `eq x y` or `x = y`. The equality `refl x` is the identity at an object. An element can be eliminated in a dependent family. | Direct terminology. A path in a geometric model interprets an equality. The type itself carries whatever higher equalities the theory gives it. [Equality](../Foundation/Equality.v) |
| Path concatenation, inverse path | `Eq.concat p q` composes the first equality with the second. The inverse `Eq.inv p` exchanges the endpoints of `p`. Write `(p · q)%_eq` and `p⁻¹%_eq`. | Direct terminology. Units, associativity and inverses express the groupoid laws by equalities. [Equality algebra](../Foundation/Equality.v) |
| Path induction, J, based path induction | `eq_rect` varies both endpoints. `eq_dom_rect` holds the source fixed and varies the target. `eq_cod_rect` holds the target fixed and varies the source. Supply the family and its value at reflexivity. | Presentations with different motives. The two based eliminators support independent carrier and motive universes. [Eliminators and examples](equality-elimination.md) |
| Transport, action on paths, dependent action on paths | `transport P p u` substitutes along `p` in a family. `ap f p` applies a map to an equality. `apd s p` gives a lift for a dependent section. | Direct operations with different sources and targets. Their computation at reflexivity explains how equality effects substitution. [Equality](../Foundation/Equality.v) |

## Dependent and higher equalities

| Conventional terminology | HoTTM and mathematical meaning | Relationship and source |
| --- | --- | --- |
| Dependent path, pathover, Coq-HoTT `DPath` | `Sig.lift P p u v` fixes the base equality and both fiber endpoints. It unfolds to `transport P p u = v`. | Transport presentation. The description of equality of total pairs uses a dependent sum over all possible base equalities. `equiv_sig_eq` gives an equivalence from total equality to that sum. `sig_eq` identifies the two types by univalence. [Lifts](../Foundation/Equality.v) · [Sigma identity](../Foundation/Equivalence.v) |
| Path square, commutative square of paths | `EqSq p p' q q'` is a filler of four specified boundary equalities. `EqSq.of_boundary` turns equality of the two composites into a square and gives the inverse comparison. | Equivalence between an inductive square and its boundary equation. An ordinary commuting square of functions has different data. [Equality squares](../Foundation/EqSquare.v) |
| Path cube, dependent square or cube | `EqCube` fills six compatible equality squares. `DepEqSq` and `DepEqCube` ask for coherence over a specified base square or cube. Their boundaries include the data in the family. | Higher-dimensional presentations. The names specify the dimension and distinguish an internal equality diagram from a geometric cell. [Squares](../Foundation/EqSquare.v) · [Cubes](../Foundation/EqCube.v) |

## Graphs and realizations

| Conventional terminology | HoTTM and mathematical meaning | Relationship and source |
| --- | --- | --- |
| Graph quotient, typal quotient, graph realization | A `Graph` specifies object and arrow types with domain and codomain maps. Its realization `FreeEqGrpd` freely supplies an equality for each arrow. To map out, give an image of each object and an equality for each arrow. | Different presentations of the homotopy coequalizer of domain and codomain. The output has unrestricted higher equality. `FreeEqGrpdRel` presents the input by a family of arrow witnesses between pairs of objects. [Graph interface](../Foundation/FreeEqGrpd.v) · [Kraus and von Raumer, §1.2](https://arxiv.org/abs/1901.06022) |
| Vertex or point constructor, edge or path constructor | `FreeEqGrpd.obj x` is the image of an object, and `FreeEqGrpd.mor a` goes from the image of the domain to the image of the codomain. The recursor computes on `obj` by reduction and on `mor` by the stated equality rule. | Direct correspondences. An input arrow is a generator. Its image lies in an equality type and therefore has an inverse there. [Eliminator and computation](../Foundation/FreeEqGrpd.v) |
| Free groupoid, groupoid completion, localization | A graph presents generating arrows with specified endpoints. For an existing category, groupoid completion respects its identities and composition while inverting its arrows. Localization specifies which arrows to invert and has a universal property for functors doing so. | Related constructions. Applying `FreeEqGrpd` to the underlying graph alone supplies no relations expressing a category's composition. An ordinary free groupoid uses sets of morphisms. The HoTTM graph interface imposes no such truncation. [Graph realization](higher-inductives.md#graphs-and-their-realizations) · [Lurie, Higher Topos Theory, §1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf) |
| Nerve, skeleton, spine | The nerve records composable strings and their face and degeneracy maps. The 1-skeleton of a simplicial set is generated by its vertices and all its edges. The spine of an ordered simplex is generated by its consecutive edges. For a triangle, the 1-skeleton also contains the edge from vertex 0 to vertex 2. | Distinct simplicial constructions. A category's skeleton is another use of the word, referring to a full subcategory with one object per isomorphism class. None of these constructions is a name for the graph realization or for its cocone. [Lurie, §1.1.2 and §2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf) |

## Colimits, limits and quotients

| Conventional terminology | HoTTM and mathematical meaning | Relationship and source |
| --- | --- | --- |
| Sequential colimit point and glue constructors | `Sequential.incl n` is a leg. For a stage map `f n`, `Sequential.eq_cocone n x` goes from `incl n x` to `incl (succ n) (f n x)`. The recursor extends any family of legs with these compatibilities. | Categorical presentation. `sequential_maps_equiv` proves an equivalence from the type of cocones with specified target to the type of maps out. Remembering the chosen compatibility matters for a general target. [Construction](../Foundation/Sequential.v) · [Universal property](../Mathematics/SequentialColimits.v) |
| Coequalizer path, pushout glue | `coequalizer_eq_cocone` equates the two composites through `coeq`. For a span, `pushout_eq_cocone` equates the composites through the left and right injections at a common source point. | The equality belongs to the canonical cocone. A target cocone supplies its own equality. Descent data may instead specify an equivalence of fibers, such as `overlap_equiv`, whose univalent image identifies the fibers. [Standard HITs](../HIT/Standard.v) · [Coequalizers](../Mathematics/Coequalizers.v) · [Pushouts](../Mathematics/Pushouts.v) |
| Product cone, product topology | Projections are the legs pointing *out of* a product. `product_universal` characterizes continuity of a map into the product topology by continuity of its components. | Dual direction of the cocone. The indexed family is a discrete diagram, so there are no generating transitions requiring named compatibility equalities. [Product property](../Mathematics/Topology/Maps.v) · [Binary case](../Mathematics/Topology/Products.v) |
| Propositional truncation, set truncation, set quotient | `PropTrunc` reflects into propositions. `SetTrunc` reflects into sets. `SetQuotient` set-truncates a relation's graph realization. `quotient_eq_cocone` sends a relation witness to equality of its two classes. | Reflection changes which targets have the universal property. An unrestricted graph with one vertex and a loop presents a circle. Identifying those vertices in a set quotient retains no choice of loop. [Truncation](../Foundation/PropositionalTruncation.v) · [Set reflection](../Foundation/Truncation.v) · [Quotients](../Foundation/Quotient.v) |

## Equality, equivalence and transfer

| Conventional terminology | HoTTM and mathematical meaning | Relationship and source |
| --- | --- | --- |
| Equivalence of types, univalence | `Equiv` bundles a map with half-adjoint equivalence data. `idtoequiv` reads an equality as a correspondence, and `ua e` identifies its endpoints in a common universe. Substitution then carries whole families of structures and statements. | `univalence_equiv` relates the two types of witnesses by equivalence. The particular term `ua e` is a synthetic equality of the objects. The transport computation for `ua` is propositional. A structure identity principle must also account for operations and laws. [Univalence](../Foundation/Equivalence.v) · [Transport along univalence](../Mathematics/UnivalentFamilies.v) |
| Homotopy, function extensionality | `f ∼ g` is pointwise equality. `happly` evaluates an equality of functions at arguments. `funext_equiv f g` relates homotopies to equalities of functions, and `funext f g` identifies those two witness types. | Explicit equivalence and synthetic equality are separately available. The witness type determines the direction needed by a client. [Homotopy](../Foundation/Homotopy.v) · [Function extensionality](../Foundation/Equivalence.v) |
| Transport of theorems, parametric transfer | `trocq_path` uses an identification or its registered equivalence companion to transfer data or a proof. `Univalence Theorem` can expose the mathematical equality and retain the actual maps. | A relational transfer may use weaker data than an identification of types. Inspect admissible direction and variance, especially in function domains. The transferred theorem has the assumptions supported by its relation. [Tutorial](trocq-tutorial.md) · [Bridge](../Infra/Trocq/Bridge.v) |

The HoTT Book develops identity, univalence, higher inductive types and truncation in Chapters 2, 6 and 7. Its path terminology provides another route into these entries. [Homotopy Type Theory](https://homotopytypetheory.org/book/)
