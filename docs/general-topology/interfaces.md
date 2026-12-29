# Interfaces, migration and scope

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Chapters](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md#reading-order) · [Declaration index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Choosing a representation

| Task | Start with | Typical next step |
| --- | --- | --- |
| Vary the topology on a type | `T S : Topology X` | `topology_ext T S`, or a common basis |
| Compute a distance or a convergence threshold | `d : Metric X`, `metric_rate d p x` | [metric topology, moduli and error estimates](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) |
| Enter the category of spaces | `space_at s T` with `s : is_set X` | `morphism f c`, then `Category.compose` |
| Keep a function already in use | `c : continuous T S f` | `continuous_compose`, `closure_image` |
| Construct an element of a function space | `ContinuousMap.literal` | apply it directly or project `ContinuousMap.witness` |
| Use a homeomorphism on elements | `homeo_equiv h` and its inverse | `homeomorphism_compose` |
| Substitute equal spaces | `homeomorphism_space_eq h` | `transport` in the family being studied |
| Extend a space with a point, subset or separation property | a flat child of `TopologicalSpace` | its parent projection or a structure over the fixed parent |
| Work on a subset | `subspace T A` for points, `compact T A` or `connected T A` for ambient tests | `subspace_of` for a bundled subspace |

For a space $X$, `TopologicalSpace.carrier X` is the type of points. `topology X` is the topology on that type. The [bundled constructions](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/GeneralTopology.v) retain the underlying dependent product, dependent sum, subtype or set quotient. They supply the sethood proof at the point of bundling. Use `product_space`, `sum_space`, `identification_space` and `attached_space` when a whole object is needed.

## Building structures and using their generated interfaces

A [flat structure](https://github.com/hbshim/HoTTM/blob/main/docs/ProdInductive.md) has an owner namespace. Write `S.literal` to construct it with named fields. `Print Structure S.` in Rocq shows the available fields, inherited origins, coercions and predicates. `Check @S.field.` exposes hidden parameters. Selective exports let you write the type name itself without its namespace in many cases. A projection can still need qualification, particularly when two structures have a field named `map` or `carrier`.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.

Definition mark (X : TopologicalSpace) (x : TopologicalSpace.carrier X) :
  PointedSpace.PointedSpace :=
  PointedSpace.literal {|
    carrier := TopologicalSpace.carrier X;
    carrier_set := TopologicalSpace.carrier_set X;
    topology := topology X;
    point := x |}.

Definition mark_over (X : TopologicalSpace) (x : TopologicalSpace.carrier X) :
  PointedSpaceStructure.PointedSpaceStructure X :=
  @PointedSpaceStructure.literal X {| point := x |}.

Example mark_value (X : TopologicalSpace) (x : TopologicalSpace.carrier X) :
  PointedSpace.point (mark X x) = x := refl _.

Example inherit_topology (X : TopologicalSpace) (x : TopologicalSpace.carrier X) :
  topology (PointedSpace.space (mark X x)) = topology X := refl _.
```

`mark` supplies all fields of a new object. `mark_over` supplies only the additional data at an existing parent. `PointedSpace.space` reconstructs the parent from the inherited fields. The topology of the result computes as above. Similarly `TopologicalPair` singles out a subset, `HausdorffSpace` adds separation and `CompactHausdorffSpace` adds compactness to a Hausdorff parent. `forget_compact` follows both parent projections. For a map of pairs test containment in a preimage with `map_of_pairs`. For a pointed map use `pointed_map` to check equality of the distinguished values. A `retraction` restricts to the identity on the indicated subspace. `retract` truncates its existence and `retract_closed` uses Hausdorffness.

Generated [predicates and completions](https://github.com/hbshim/HoTTM/blob/main/docs/derive-predicates.md) are calculated from the declaration. A field predicate records what is needed to finish the structure at a candidate field with its dependencies fixed. A terminal `pred` gives the type expected at the final field with its dependencies supplied. These types may contain mathematical data.

```rocq
Example finish_map {X Y} (T : Topology X) (S : Topology Y) (f : X → Y)
  (c : continuous T S f) : ContinuousMap.map_pred T S f := c.

Example complete_at_topology {X} (s : is_set X) (T : Topology X) (x : X) :
  PointedSpace.topology_pred X T := (s,x).

Example supply_separation (X : TopologicalSpace) (h : hausdorff (topology X)) :
  HausdorffSpaceStructure.pred X := h.

Example fixed_point_data (X : TopologicalSpace) :
  PointedSpaceStructure.pred X = TopologicalSpace.carrier X := refl _.
```

The second example retains both sethood and a point. Requiring `topology` fixes the carrier but does not determine either of these fields. In the third and fourth examples the parent has already been fixed. The [index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md) distinguishes the five fixed-parent structures along with the nineteen declared structure types. It lists generated names exported here. Additional derivation commands in the general structure manual are separate operations.

For recursion on a finite family expression, the ordinary constructors `meet_unit`, `meet_generator`, `meet_pair` and the eliminator `FiniteMeet_rect` expose exactly its branches. The indexed relation `attaching_relation` has constructor `attach_edge`. Its quotient equation is `Attaching.cocone`. These inductive types represent syntax or evidence, distinct from named bundles of mathematical fields.

## Notation and equality

Use `Local Open Scope subset_scope.` within an example. The subset infixes `∩` and `∪` associate to the left at levels 40 and 50. `⊆` is nonassociative at level 70. A scope annotation on the entire expression also works. The short field notations are parsing aliases. Rocq may print the qualified names.

```rocq
Example read_back {X} (A B C : Subset X) :
  (A ∪ B ∩ C)%subset = join A (meet B C) := refl _.

Example compare_values {X Y} (f g : X → Y) (h : pt_eq f g) :
  f = g := funext_equiv f g h.
```

| Comparison | What the evidence permits |
| --- | --- |
| Conversion | `refl _` succeeds even with variables when the two terms reduce to the same expression. |
| `p : a = b` | Rewrite or transport. This can require mathematical work even when the objects have the same elements. |
| `P ↔ Q` | Use the forward or reverse implication. For proposition-valued subsets, `subset_ext` upgrades mutual inclusion to a path. |
| `e : X ≃ Y` | Apply a map and an inverse with their laws. A topology still requires continuity data. |
| `f ∼ g` | Apply the pointwise equality at a point. `funext_equiv` gives a path of functions. This is independent of any parameter interval. |
| `Homeomorphism T S` | Use the carrier equivalence continuously in both directions, or obtain an isomorphism in the category of spaces. |
| `T = S` | Substitute topologies on a single fixed carrier. |
| `X = Y` for spaces | Substitute entire bundled objects, possibly changing the type of points. |

See [categorical equality](https://github.com/hbshim/HoTTM/blob/main/docs/categorical-equality.md) for the role of equality structures and [Chapter 8](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md) for the topological application. The equality quiver, category and groupoid describe identifications of terms. They do not supply topological paths or a fundamental groupoid of a topological space.

## Migrating an earlier client

| Earlier use | Current use |
| --- | --- |
| `interior I A` with chosen interiors | `interior T A` for the large predicate, `small_interior I A` for the original field `InteriorOn.interior` |
| laws `interior_below` through `interior_meet` on a representative | pass `T` for the large laws, or use the corresponding `small_interior_…` name with `I` |
| `Interiors T` in earlier discussions | the current structure is `InteriorOn T`. `interior_open I A` refers to its small output. |
| `closure I A` by complement of an interior | `closure T A` for the intersection, `negative_closure I A` for the old expression |
| `closure_closed I A` | `negative_closure_closed I A` on the small expression. Use `closure_idempotent T A` to take the intersection closure twice. |
| `boundary I A` and relative tests carrying chosen interiors | use `boundary T A`, `relative_closure`, `closure_image` and `homeomorphism_closure` without that choice |
| bundled `discrete_space` and `indiscrete_space` in the cumulative file | both definitions now live in [SpaceIdentity](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v) and remain exported |
| continuous arrows as pairs with `.1` and `.2` | use `ContinuousMap.map` and `ContinuousMap.witness`, or apply the arrow to a point directly |

The countable constructions in [Sequences](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Sequences.v) and [Baire](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Baire.v) use arithmetic from [NaturalArithmetic](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v). A client using the addition laws directly should import that module. The topology imports and the names of the sequence tests are unchanged.

The [operator chapter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) compares the discrete computations. A fixed point assertion about a large predicate and a proof of closedness of a small subset have different types. Do not replace one with the other by an unqualified rewrite.

## Logical and size boundaries

The [logic module](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Logic.v) distinguishes the types `LEM` and `DNE` from their inhabitants. In this revision `lem` is assumed and `dne` is derived. Query `Print Assumptions` for transitive dependencies. For example `closure_image` uses the closed-superset test directly. `closure_meets` obtains positive meeting information by double negation elimination. The distinction matters on a discrete space, where the complement formula can recover only double negated membership without that step.

Universe polymorphism permits a new instantiation at each use. It does not turn a predicate quantifying over a powerset into a predicate in that same powerset. Nor does it turn compactness for a given size of covering family into compactness at all larger sizes. Several structures disable cumulative variance inference locally while retaining polymorphism. The [integration client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/GeneralTopology.v) checks both strict orderings of the carrier and membership universes, the rejected small neighborhood formula, and computations on variable inputs.

The library is experimental. Theorems requiring simultaneous selections, maximal refinements or a chosen sequence of stages state these inputs explicitly. It contains no general choice operation or resizing theorem. The [metric branch](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) uses the ordered real ring, including its transitive classical dependencies. It proves sequential completeness of the real line. Filter completeness from sequential completeness requires the stated sampling data. An interval theory, general metrization theorems and a construction of arbitrary completions are still outside this implementation. The universal extension interface, completeness criteria and predicates about continua do not construct all compactifications, completions or irreducible continua. Consult [compactness](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md), [connectedness](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/connectedness.md), [uniformities](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md) and [functions](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md) for the hypotheses of the implemented results.
