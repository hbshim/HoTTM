# Universe minimization in HoTTM

HoTTM exports `Unset Universe Minimization ToSet` from `BasicTypes`. In Rocq 9.1.1 this preserves the opportunity to generalize a flexible universe whose lower bound would otherwise be chosen as `Set`. Ordinary minimization and constraints from the term still apply. In particular, changing the flag can cause two occurrences to share a level. Inspect the discharged declaration to find out what a caller can instantiate. [Project setting](../Foundation/BasicTypes.v) · [Rocq 9.1.1 universe reference](https://github.com/rocq-prover/rocq/blob/V9.1.1/doc/sphinx/addendum/universe-polymorphism.rst)

## Choosing the interface

1. Identify the mathematical levels first. A type and its propositional truncation may live in different universes. The members of a concrete finite indexing set may genuinely live in `Set`.
2. Start with the project default. Name the independent levels at the declaration or section where they enter the mathematics. For example, `PropTrunc_rec` names its generator, target and truncation universes. Its upper bound can be instantiated by a caller. `merely` allows the result to be a proposition in a larger universe than its carrier.
3. Compare both settings at the same source and dependencies. Use `Set Printing Universes.` and `About` after section discharge. Exercise strictly ordered inputs, both orderings where appropriate, and conversion on variables as well as constructors. Generated declarations and implicit arguments are part of the interface. Replay the same clients on the finished library after changing any imported universe interface.
4. Keep a local exception when a real client loses a meaningful universe instance, a small model acquires many incidental levels, or generated small-sort schemes benefit throughout. Give the scope and the affected declaration in a source comment. For an ordinary proof, prefer a short local scope to repeated instances of large dependent interfaces.
5. Measure performance claims with the same Rocq and build flags. Compare full clean builds, individual compilation times and object sizes separately. A change in context length need not have a measurable effect on compilation time or even the same sign as the change in object size.

## Indices and fibres

For a hom-family $H : A \to A \to \mathcal U_h$ with $A : \mathcal U_o$, the level $o$ bounds the object type and $h$ bounds each hom-type. In `Category@{o h}` a fixed pair of objects can index a small hom even when all objects together form a larger type. The total type of arrows $\sum_{a,b:A} H(a,b)$ stores the objects as well. Accordingly, `total_quiver@{o h s}` asks for $o \leq s$ and $h \leq s$. This concerns size. A hom being a set is a condition on its equalities. [Indexed quivers](../Foundation/Quiver.v) · [Categories](../Foundation/Categories.v)

Rocq’s `-indices-matter` makes the types of inductive indices contribute to the universe of each fibre. For example, an edgeless quiver can have arbitrarily many objects and an empty, small hom at every pair.

```coq
Inductive NoArrow@{o h |} (A : Type@{o}) : A → A → Type@{h} := .
```

With HoTTM’s default, Rocq accepts this closed universe context. With `-indices-matter`, the same declaration requires $o \leq h$, ruling out a small fibre over a large index type. HoTTM keeps the default and states the bounds required by each presentation. Its native equality on a type at level $u$ takes values at $u$, so the edgeless quiver example makes no resizing claim about identity types. This typing flag governs inductive declarations. `Universe Minimization ToSet` separately governs flexible levels during elaboration. [Native equality](../Foundation/Equality.v) · [Rocq 9.1.1, correctness rules for inductive types](https://rocq-prover.org/doc/V9.1.1/refman/language/core/inductive.html)

## Results from the library

Twenty-one of the 26 HoTTM source files with a local enabling command now use the default throughout. Five files retain their existing scope. The HIT command also emits one documented setting inside each generated module.

| Retained scope | What the experiment establishes |
| --- | --- |
| `Equality.v`, section `Identity` | The generated `eq_rec` has one universe. Removing the option adds a proof level. The original audit measured the same contexts and terms for its other 58 declarations. The dependent operations now follow the projection-lift construction. [Equality](../Foundation/Equality.v) |
| Generated HIT modules | Across the five standard HITs, disabling the setting changes 18 of 120 kernel names and introduces 26 auxiliary levels. The differences concern the `Prop` induction rules and their computation rules. The type-valued recursors still support motives above and below the carrier. [Generator](../Infra/plugin/hit_declare.ml) · [Closed clients](../Tests/HIT/Universes.v) |
| `FundamentalTheoremOfArithmetic.v` and its earlier version in Git history | The balance tactic and the addition it recognizes must agree on their universe instances. Removing the switch breaks `integer_add_assoc`. Pinning only the notation and the quoted addition at `Set` moves the failure further into the earlier development. [Arithmetic](../FundamentalTheoremOfArithmetic.v) · [Earlier development](https://github.com/hbshim/HoTTM/blob/b926ed40745e9ae8170380d27f7590423bcecd74/FundamentalTheoremOfArithmetic_bak.v) |
| `FermatLittleTheorem.v` | The single-universe `Enumeration` of a type by `Fin n` does not elaborate as written without the option. Making the small Sigma and finite index explicit restores that declaration, but entails a much more expensive file-wide experiment. [is_finite enumerations](../FermatLittleTheorem.v) |
| `ProjectionExample.v` | This counterexample uses the natural numbers at `Set`. Without the setting `natural_set` grows from 1 level and 1 constraint to 15 and 13. Across the file the increase is 208 levels and 167 constraints. [Concrete projection](../Mathematics/Topology/ProjectionExample.v) |

On the original dependencies, dropping the setting in the topology operators, subspaces, products and quotient maps rejected clients at strictly ordered universes. Rerunning the same clients after revising their dependencies changed the decision. All 93 kernel entries in the operators and all 19 in subspaces agreed with and without the candidate local scopes. For product projections, binding `T := product_topology S` once lets the subbasis index and the witnesses of openness have different levels. In the quotient-map criteria, explicit levels distinguish the witness of surjectivity from the topology witnesses. The closed-map proof can instantiate the foundational double-negation theorem at the membership universe. The open and closed criteria support different strict orderings. [Products](../Mathematics/Topology/Products.v) · [Quotient maps](../Mathematics/Topology/Quotients.v) · [Ordered-universe clients](../Tests/Integration/GeneralTopology.v)

For the type-sequence foundation (then `Sequential.v`), Rocq checked all 25 transparent functions against the opposite setting by reflexivity at the original instances. For `Propositions.v`, all 19 kernel entries were unchanged in the same-source comparison. The topology regressions exhibit a carrier with membership strictly above `Set`, a union indexed below membership, and a neighborhood base whose mere inhabitant is formed at a higher level. [Sequential colimits](../Foundation/TypeSequence.v) · [Topology clients](../Tests/Integration/GeneralTopology.v)

| Exported declaration | Original levels / constraints | Revised levels / constraints | Meaning |
| --- | ---: | ---: | --- |
| `TypeSequence.cocone` | 1 / 0 | 1 / 0 | The diagram and colimit share the specified level. |
| `TypeSequence.rect` | 3 / 2 | 3 / 2 | Carrier and motive have a common upper bound. |
| `PropTrunc_rec` | 4 / 4 | 4 / 3 | Keeps a separately chosen truncation level and the former upper bound. |
| `PropTrunc_ump` | 7 / 9 | 7 / 8 | The recursor can use the already available level of its function space. |
| `merely` | 3 / 3 | 3 / 2 | The proof bound need only exceed the input level. |
| `SetTrunc_rec` | 7 / 7 | 7 / 6 | The set reflection may live above its generators. |
| `Quotient.rec` | 9 / 9 | 8 / 7 | Removes an auxiliary level while the relation, carrier, quotient and target retain their roles. |
| `ClosureOperator` | 5 / 6 | 6 / 6 | The additional parameter generalizes subset membership. |

Counts are kernel universe binders and stored constraints, including explicit floors against `Set`. The source-level regression tests witness what those counts mean. [Truncation checks](../Tests/Integration/HigherInductives.v) · [Topology checks](../Tests/Integration/GeneralTopology.v)

In matched clean builds of the categorical revision before and after the policy change, the same 99 project `.vo` files totaled 84,321,511 and 84,336,744 bytes, including the new regressions. Five alternating recompilations per variant, following a warm-up, gave median wall times of 0.270 and 0.280 seconds for sequential colimits, 0.441 and 0.421 seconds for the topology operators, and 1.652 and 2.045 seconds for indexed products. The corresponding product CPU medians were 1.617 and 1.895 seconds. These workstation timings include concurrent activity. The revised product file took longer in this comparison and supports the independent index at both projection theorems. The other files give no consistent performance ordering for the two policies.
