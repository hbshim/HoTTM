# HoTTM

HoTTM explores how to do mathematics in homotopy type theory (HoTT) using Rocq. It builds from identity types, transport and equivalences to higher inductive types, truncations and set quotients. Two arithmetic experiments and an incremental development of general topology put these foundations to use in ordinary mathematics. [Doing mathematics in HoTTM](docs/HoTTM-manual.md)

## Mathematical perspective

HoTTM uses dependent type theory as a language for doing mathematics. An equality belongs to the theory and permits substitution in every dependent construction. A geometric model can interpret it as a path. A topological space, by contrast, carries an explicitly specified topology. The distinction matters when choosing what data to ask for in a theorem.

A universal property often explains a construction more directly than its generators alone. For a sequential colimit, the stage inclusions are the legs of the canonical cocone. Inside the colimit, the inclusion of $x$ at stage $n$ equals the inclusion of its transition image at stage $n+1$. To define a map out, give maps from the stages and an equality making each transition commute. For an identification of types, an equivalence gives an equality by univalence. A single substitution can then carry a construction and its laws across that identification. Trocq supports transfer along registered correspondences, including cases where the actual maps matter. [Substitution and structures](docs/HoTTM-manual.md#substitution) · [Transfer](docs/trocq-tutorial.md)

The introductory dictionary starts with types and elements, indexed families, sections and total objects. Its first two columns translate between the languages of dependent type theory, HoTT, category theory and ordinary mathematics. The third gives the corresponding HoTTM notation and declarations. The entry for a sequential colimit, for example, distinguishes its canonical legs and their compatibility from the complete cocone. [Mathematical terminology](docs/terminology.md) · [Introductory table in the manual](docs/HoTTM-manual.md#mathematical-language)

## Mathematical developments

### Arithmetic experiments (work in progress)

Both arithmetic files are **work in progress**. They test how well HoTTM’s foundations support sustained mathematical arguments, from constructing integers to computing with residue classes.

- **The fundamental theorem of arithmetic.** The development constructs the integers from formal differences of natural numbers. It studies what it takes to express unique factorization in the integer ring and recover uniqueness of prime factors for a natural number up to reordering. [FundamentalTheoremOfArithmetic.v](FundamentalTheoremOfArithmetic.v)
- **Fermat’s little theorem.** This file builds on the first. It explores how to count a finite type given the mere existence of an enumeration, relate the orders of a finite group and a subgroup using cosets, and prove congruences in residue rings. [FermatLittleTheorem.v](FermatLittleTheorem.v)

### General topology

The topology library covers open sets, neighborhoods, bases, continuity, subspaces, products, quotients and attachments. Its unbundled interface lets several topologies share a carrier. Classical results take explicit hypotheses such as excluded middle or double-negation elimination. [General topology guide](docs/general-topology.md) · [Public module](Mathematics/GeneralTopology.v)

For example, the interior of a subset of a discrete space computes to the subset itself. Reflexivity proves this directly.

```coq
From HoTTM.Mathematics Require Import GeneralTopology.

Example discrete_interior_example {X : Type} (A : Subset X) :
  interior (discrete_interiors X) A = A := refl A.
```

## Foundations and proof tools

The modules in `Foundation/` form a cumulative chain. Import the stage a proof needs, or import `HoTTM.Foundation.HigherInductives` for the whole chain and the standard higher inductive constructions. The modules in `Mathematics/` build on that chain and cover equality algebra, families, smallness, truncation levels, pushouts and sequential colimits. [Foundational order](docs/HoTTM-manual.md#foundational-order) · [Mathematical library and source credits](docs/native-mathematics.md) · [Higher inductive types](docs/higher-inductives.md)

The manual’s examples can be stepped through in Proof General. They show how to choose an elimination motive, descend operations to a quotient and verify computation rules. When writing a proof, `eq_elim? p.` displays the path-induction rules available for `p` in the current context. [Manual examples](docs/examples/Manual.v) · [Equality elimination](docs/equality-elimination.md) · [Proof tactics](docs/tactics.md)

The vendored Trocq backend transfers results across relations and equivalences using HoTTM’s equality. Its tutorial starts with transferring a single value. The developer reference covers registration, universe audits and kernel checks. [Trocq tutorial](docs/trocq-tutorial.md) · [Developer reference](docs/trocq-architecture.md)

## Build and check

From the repository root, build HoTTM in its pinned Nix environment. The project uses Rocq 9.1.1 with `-noinit`. The build keeps compiled objects in a machine-local cache. [Toolchain and editor setup](docs/build-portability.md)

```sh
nix develop --command make -j8 all
```

For individual checks, enter `nix develop` and run the matching target.

| Command | Scope |
| --- | --- |
| `make -j8 foundations` | Build the foundational chain through `HigherInductives`. |
| `make -j8 integration` | Check public imports, computation rules, tactics and the general topology client. |
| `dune build @docs/examples/runtest` | Compile the manual examples and check the shared introductory table. |
| `make -j8 trocq` | Build the core and install the vendored Trocq backend in the local cache. |
| `make -j8 check-isolated` | Build and test Trocq with a private installation and check its compiled proofs. |

## Licensing

The repository is publicly readable. A general reuse license for the original HoTTM code and writing is still undecided. Material from Coq-HoTT, Rocq and Trocq carries its own licenses and credits. [Licensing and third-party notices](LICENSE.md)
