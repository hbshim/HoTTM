# General topology

[Mathematical reference](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [HoTTM](https://github.com/hbshim/HoTTM/blob/main/README.md)

General topology in HoTTM is experimental. The starting point is a family of open subsets of a type. We can compare several such families without changing the type of a point. When the space itself is the object of a construction, we specify that its points form a set and bundle the topology with the carrier. Continuous maps between these bundles are the arrows of the category of spaces.

This reference covers the implemented library. Each chapter is an independent Rocq client. Read its examples in order, with one fresh session per chapter. The [declaration index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md) connects names, field interfaces and source lines to the explanations.

## Getting started

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.
Local Open Scope subset_scope.

Example from_discrete {X Y} (S : Topology Y) (f : X → Y) :
  continuous (discrete X) S f :=
  λ V v ↦ One.pt.

Example pullback {X Y} (f : X → Y) (V : Subset Y) (x : X) :
  preimage f V x = V (f x) := refl _.
```

The first example uses the definition of the discrete topology. Every subset is open, so the inverse image test asks for a point of the unit type. The second equality holds by reduction with all inputs still variables. Try replacing `discrete X` by an arbitrary `T` in the first example. One now needs an argument that the preimage is open in `T`.

The [public import](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/GeneralTopology.v) exports the subject modules and the topological constructions in category theory. For smaller dependencies, use a subject import such as `From HoTTM.Mathematics.Topology Require Import Maps.` For general facts about limits or adjunctions also import `HoTTM.Mathematics.CategoryTheory`. See [category theory](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md) for a worked example.

## Reading order

| Part | Mathematical question | Read next |
| --- | --- | --- |
| I | How do we describe a space? | [1. Subsets, opens and bases](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/spaces.md), then [2. Neighborhoods, interior and closure](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) |
| II | How do we compare spaces and construct new ones? | [3. Continuity, subspaces and identity](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md), then [4. Products, quotients and attachments](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/constructions.md) |
| III | How do local tests detect global properties? | [5. Filters, nets and sequences](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md), [6. Separation, covers and compactness](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md), then [7. Components and continua](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/connectedness.md) |
| IV | What can an arrow or a diagram tell us? | [8. The category of spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md) |
| V | How can we compare points uniformly and study families of maps? | [9. Uniformities and proximity](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md), then [10. Spaces of functions](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/functions.md) |
| VI | How does a distance recover the topology, and what can an estimate compute? | [11. Metric spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) |
| Reference | Where is a result declared and which names have moved? | [Declaration index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md) and [changes and limits](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/interfaces.md) |

The dependency order has branches. [Subsets](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Subsets.v) and [spaces](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Spaces.v) support bases and the local definition of interior. Maps use both. The final topology leads to quotients and gluing. The initial topology leads to products, nets and the evaluation of functions. Filters supply a common language for compactness and completeness. Connectedness also uses separation and compactness. On a separate branch the [category of spaces](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v) uses [structured maps](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v). Its [limit and extension theorems](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v) draw on the general categorical library. These branches can be read independently of the metric theory. [Metric spaces](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) bring the [real order](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealOrder.v) together with the neighborhood, filter and uniformity constructions. This branch uses the [norm](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v) for the metric on the real line and [rational error estimates](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v) for its completeness. The cumulative import includes all of these topology modules. For just balls and their topology use `From HoTTM.Mathematics.Topology Require Import Metrics.`

## Reading the notation

| Expression | Meaning and use |
| --- | --- |
| `A x`, `is_open T A` | A proposition is used through its carrier. An element is evidence of membership or openness. |
| `A ⊆ B`, `A ∩ B`, `A ∪ B` | Open `subset_scope` locally or annotate the whole expression as `(A ∩ B ⊆ C)%subset`. Intersection binds more tightly than union. |
| `(distance d x y < r.1)%metric` | The distance is less than the positive radius. Open `metric_scope` locally for `<`, `≤` and `+` on reals. |
| `∑ x, P x`, `exists_merely P` | The first supplies a witness by projection. The second is a proposition, obtained by truncation. |
| `p.1`, `p.2` | Projections of dependent pairs. For a mathematical structure use named fields such as `ContinuousMap.witness f`. |
| `P ↔ Q`, `A ≃ B` | Two implications, or a map with equivalence data. Use `.1` and `.2` for the implications, `Equiv.map` and `Equiv.inverse` for the maps. |
| `f ∼ g`, `f = g` | Pointwise equality and equality of functions. Function extensionality passes from the first to the second. |
| `(p · q)%_eq`, `(p⁻¹)%_eq`, `(g ∘ f)%cat` | Explicit scopes for paths and categorical composition. Ordinary composition of functions also uses `∘`. |
| `T = S`, `X = Y` | A path between structures on a fixed carrier, or between bundled spaces. The latter can change the carrier. |

The proof terms use HoTTM's [equality](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v), [pointwise equality](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PointwiseEquality.v) and [univalence infrastructure](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v). A definitional computation can be checked with `refl _`. A constructed path supports `transport` even when it does not compute on open terms. A homeomorphism provides two continuous functions. [Chapter 3](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md) proves the separate step from these functions to a path of spaces.

## Running the chapters

From the repository root, enter `nix develop` and run `make all`. In that shell the following commands use the [existing extractor](https://github.com/hbshim/HoTTM/blob/main/docs/examples/check_examples.py) and the compiled project. They do not depend on a vault, generated site or editor configuration.

```sh
set -eu
out=$(mktemp -d)
for page in docs/general-topology.md docs/general-topology/*.md
do
  if grep -Eq '^```(rocq|coq)$' "$page"
  then
    python3 docs/examples/check_examples.py "$page" > "$out/TopologyChapter.v"
    rocq c -q -noinit -R "$DUNE_BUILD_DIR/default" HoTTM "$out/TopologyChapter.v"
  fi
done
```

Each invocation compiles a fresh client, including the examples in the interface notes. The declaration index is lookup material. The [topology integration tests](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/GeneralTopology.v) and [category clients](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/OrdinaryCategoryTheory.v) additionally check computation on symbolic inputs and explicit universes. Run `make integration` and then `make check-kernel` for project verification. Use `Print Assumptions` on the theorem actually applied when logical dependencies matter.
