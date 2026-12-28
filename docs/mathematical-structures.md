# Mathematical structures in HoTTM

## Naming a Sigma bundle

Use a flat `Prod Inductive` when a Sigma bundle denotes a named mathematical structure. Put each map, witness, and coherence path in its own field. The constructor accepts those fields directly, and the predicate generator reads the checked field types. A dependent pair such as `∑ x : A, ¬ (B x)` still uses an ordinary Sigma because it expresses a witness and its fiber. [Predicate generation and supported inductives](derive-predicates.md)

### Inverse structures

For `f : A → B` and `g : B → A`, HoTTM writes `unit f g` for `id A ∼ g ∘ f` and `counit f g` for `f ∘ g ∼ id B`. The fixed-map structures take `f` as a parameter. The bundled structures store it as their first field.

| Structure | Constructor fields in order |
| --- | --- |
| `LeftInverse f` | `LeftInverse.inverse`, `LeftInverse.unit` |
| `RightInverse f` | `RightInverse.inverse`, `RightInverse.counit` |
| `QuasiInverse f` | `QuasiInverse.inverse`, `QuasiInverse.unit`, `QuasiInverse.counit` |
| `BiInverse f` | `BiInverse.left`, `BiInverse.right` |
| `RightCoherence eps` | `RightCoherence.unit`, `RightCoherence.witness` |
| `LeftCoherence eta` | `LeftCoherence.counit`, `LeftCoherence.witness` |
| `HalfAdjointEquivalence f` | `HalfAdjointEquivalence.inverse`, `HalfAdjointEquivalence.counit`, `HalfAdjointEquivalence.right_coherence` |
| `Equiv A B` | `Equiv.map`, `Equiv.inverse`, `Equiv.unit`, `Equiv.counit`, `Equiv.right_coherence` |
| `SplitMono A B` | `SplitMono.map`, `SplitMono.inverse`, `SplitMono.unit` |
| `SplitEpi A B` | `SplitEpi.map`, `SplitEpi.inverse`, `SplitEpi.counit` |
| `QuasiInvertibleMap A B` | `QuasiInvertibleMap.map`, `QuasiInvertibleMap.inverse`, `QuasiInvertibleMap.unit`, `QuasiInvertibleMap.counit` |

These declarations use flat `Prod Inductive` fields. The raw constructors of the fixed-map structures take `A B f` explicitly, as does `Fiber.Build_Fiber` before its endpoint and fields. The inverse projections of `LeftInverse`, `RightInverse` and `QuasiInverse` take `f` explicitly and the structure implicitly. For example, `@LeftInverse.inverse A B f l` is the function applied by `l y`. All three projections of `HalfAdjointEquivalence` take `f` and the structure explicitly. The projections of `RightCoherence` take `eps` and the structure, and those of `LeftCoherence` take `eta` and the structure. Inspect each interface with `Print Structure`, for example `Print Structure RightCoherence.`

For `A : Type@{u}` and `B : Type@{v}`, `SplitMono A B`, `SplitEpi A B` and `QuasiInvertibleMap A B` live in `Type@{max(u,v)}`. The terminal `pred` families on fixed maps infer `A B`. The earlier names `LeftInverse.unit_pred`, `RightInverse.counit_pred` and `QuasiInverse.counit_pred` are transparent aliases with explicit `A B`. The other pre-existing inverse predicates also keep their explicit arguments. A completion that packages a remaining map and its laws in a Sigma has a result universe bounding both `u` and `v`. Here `eta : unit f g` and `eps : counit f g`. Fixing either law of a two-sided structure leaves the other law to supply. Fixing both maps of a one-sided structure exposes the admissible type of its sole law. [Kernel reduction tests](../Tests/Integration/InverseStructures.v)

| Application | Definitional reduction |
| --- | --- |
| `QuasiInvertibleMap.map_pred A B f` | `∑ g : B → A, unit f g × counit f g` |
| `QuasiInvertibleMap.inverse_pred A B g` | `∑ f : A → B, unit f g × counit f g` |
| `QuasiInvertibleMap.unit_pred A B f g eta`, `QuasiInverse.unit_pred A B f g eta` | `counit f g` |
| `QuasiInvertibleMap.pred A B f g eps`, `QuasiInverse.pred f g eps`, `QuasiInverse.counit_pred A B f g eps` | `unit f g` |
| `SplitMono.map_pred A B f` | `∑ g : B → A, unit f g` |
| `SplitMono.inverse_pred A B g` | `∑ f : A → B, unit f g` |
| `SplitMono.pred A B f g`, `LeftInverse.inverse_pred A B f g`, `LeftInverse.pred f g`, `LeftInverse.unit_pred A B f g` | `unit f g` |
| `SplitEpi.map_pred A B f` | `∑ g : B → A, counit f g` |
| `SplitEpi.inverse_pred A B g` | `∑ f : A → B, counit f g` |
| `SplitEpi.pred A B f g`, `RightInverse.inverse_pred A B f g`, `RightInverse.pred f g`, `RightInverse.counit_pred A B f g` | `counit f g` |
| `QuasiInverse.inverse_pred A B f g` | `unit f g × counit f g` |

Two conventions matter when extending these structures in another module.

- A fully applied parent such as `value :> Equiv A B` or `value :> Sig A B` now contributes its fields to a child `Prod Inductive`. To keep a single argument and its coercion, write `#[unflatten] value :> Equiv A B`. [Bundled parent fields](ProdInductive.md#when-a-parent-stays-bundled)
- Standalone derivations on these structures follow the parameters of the type. For example, after `Derive Completions LeftInverse.`, write `inverse_completion f g` or `@inverse_completion A B f g`. The original exported predicates in the table keep their argument conventions. [Derivation rules](derive-predicates.md)

Use `split_mono_left_inverse`, `split_epi_right_inverse`, and `quasi_invertible_map_quasi_inverse` to recover witnesses for a fixed map. The corresponding bundling functions are `split_mono_of_left_inverse`, `split_epi_of_right_inverse`, and `quasi_invertible_map_of_quasi_inverse`. The former Sigma representation of `QuasiInvertibleMap` has a different inductive head. Convert explicitly with `quasi_invertible_map_to_sigma` and `sigma_to_quasi_invertible_map`. Both round trips follow by equality induction on the structures by constructor elimination. The existing `sigma_quasi_inverse_iff_equiv` compares this Sigma presentation with equivalences. Trocq packages its maps and homotopies directly as a `QuasiInvertibleMap`. [Definitions and round trips](../Foundation/PointwiseEquality.v)

`split_mono_to_epi` and `split_epi_to_mono` exchange the maps and reverse the stored paths pointwise. Reversing twice gives back the original homotopy by path involution and function extensionality. These round trips establish `split_mono_epi_equiv : SplitMono A B ≃ SplitEpi B A`. Separately, `quasi_invertible_map_to_equiv` adjointifies quasi-inverse data, retaining both maps by reduction and supplying the triangle law. `equiv_to_quasi_invertible_map` forgets that coherence. [Duality and adjointification](../Foundation/Equivalence.v)

## Paths in a dependent sum

The dependent sum has constructor `Sig.pair` and projections `Sig.pr1` and `Sig.pr2`. The fiber of a map `f : A → B` over `y : B` is a separate structure `Fiber.Fiber f y` with fields `point : A` and `eq : f point = y`. Its predicate `Fiber.pred f y x` computes to `f x = y`. [Dependent sum](../Foundation/BasicTypes.v) · [Fiber and inverse structures](../Foundation/PointwiseEquality.v)

For `w v : ∑ x : A, B x`, the core exports

```rocq
sigma_eq_type w v : (w = v) = (∑ p : w.1 = v.1, transport P p w.2 = v.2)
```

`sigma_eq_type w v` is `ua (sigma_eq_equiv w v)`. Path induction constructs both maps and their inverse laws before function extensionality. The forward map takes `refl w` to `(refl w.1, refl w.2)`. The inverse takes `(refl x, q)` between pairs over `x` to `ap (Sig.pair x) q`. Both computations hold by `refl`. The existing axiom `ua_counit` identifies `idtoequiv (sigma_eq_type w v)` with the original equivalence. [Core definitions](../Foundation/Equivalence.v)

On a goal `w = v`, the Ltac2 tactic `sig_eq_elim.` asks for the component pair and transports it back along `(sigma_eq_type w v)⁻¹%_eq`. This is available in the core. During the Trocq build, `map4_unique` uses this tactic and `row_contracts` uses `Equiv.inverse (sigma_eq_equiv _ _)` to keep its row contraction axiom-free. After importing the bridge, `rewrite (sigma_eq_type w v).` performs the same goal transformation with the computational inverse map. [Trocq consumers](../vendor/trocq/std/RelPaths.v) · [Regression examples](../Tests/Trocq/PathTactic.v)

## Contractible types and canonical maps

`HoTTM.Foundation.PointwiseEquality` declares `Prod Inductive ContractibleType`. Given `A : Type`, `a : A`, and `h : ∏ x : A, a = x`, the constructor is `Build_ContractibleType A a h`. Its projections `ContractibleType.carrier`, `ContractibleType.center`, and `ContractibleType.contraction` compute to `A`, `a`, and `h`. The carrier coercion allows a package to be used as a type.

The generated carrier predicate `ContractibleType.carrier_pred A`, written `is_contractible A`, reduces to `∑ a : A, ∏ x : A, a = x`. Both `ContractibleType.center_pred A a` and `ContractibleType.pred A a` reduce to `∏ x : A, a = x`. Use either of these explicit families where a caller previously used `contraction A a`. The command is available from `BasicTypes` onward. [Declaration](../Foundation/PointwiseEquality.v) · [Use in weak function extensionality](../Foundation/Equivalence.v)

| Contractible space in `HoTTM.Foundation.Logic` | Center map | Computation |
| --- | --- | --- |
| `maps_from_empty_contractible A : ContractibleType` | `initial_to A : 0 → A` | `initial_to A z` reduces to empty elimination on `z`. |
| `maps_to_unit_contractible A : ContractibleType` | `terminal_to A : A → 1` | `terminal_to A x` reduces to `One.pt`. |

For any `f : 0 → A`, `ContractibleType.contraction (maps_from_empty_contractible A) f` proves `initial_to A = f`. The terminal space supplies the analogous uniqueness proof. Use the named centers to apply these functions. [Definitions](../Foundation/Logic.v)

## Propositions

`HProp@{u}` bundles a type `A : Type@{u}` with `p : is_prop A`. The literal `HProp.literal {| carrier := A; witness := p |}` has carrier `A` and stored proof `p` by judgmental computation. With a local `Import HProp.`, write `{| carrier := A; witness := p |}`. The bundle is cumulative and lives in `Type@{u+1}`.

`Prod Inductive HProp` generates `HProp.carrier_pred A`, the data needed to complete the carrier, and `HProp.pred A`, the declared type of the witness. Both reduce to `∏ (x y : A), x = y`. The notation `is_prop A` abbreviates `HProp.pred A` and is used in `has_decidable_equality`, `lem_is_prop`, and `dne_is_prop`. [Deriving predicates](derive-predicates.md)

The reversible coercion from `HProp` to `Sortclass` uses `HProp.carrier`. For `P Q : HProp`, `P = Q` is a path between packages. Write `(P : Type) = (Q : Type)` for a path between carriers. For example, `((¬ 0) : Type)` reduces to `0 → 0`.

## The De Morgan retraction

For `A : HProp` and `B : Type`, write `N = ¬ (A × B)` and `S = (¬ A) + (¬ B)`. The bundle `e := negated_product_split_epi A B : SplitEpi S N` has map `g := sum_of_negations_to_negated_product A B`, inverse `f := SplitEpi.inverse e`, and counit `g ∘ f ∼ id N`. Its inverse takes `n : N` and then branches on `lem A`. This whole function computes by `refl`. Placing the case split outside the lambda gives the same map by case analysis. The dual `m := split_epi_to_mono e` has the same maps in reversed order and its unit is the inverse of the counit. For `A = B = 0`, an equivalence would identify the two inhabited coproduct tags. The regression derives an inhabitant of `0` from that identification. [Construction](../Foundation/Logic.v) · [Computation and counterexample](../Tests/Integration/MathematicalStructures.v)

`SplitInj.toParam (split_mono_left_inverse m)` gives `Param42b.Rel N S` with graph `f n = s`. Import `Trocq.Trocq` and `HoTTM.Infra.TrocqBridge` and pass that relation to `trocq_relation`. In a codomain, it sends `h : X → N` to `f ∘ h`. In a domain, it sends `k : N → X` to `k ∘ g`. Both computations hold by `refl`, and restriction back recovers each map up to homotopy. The dual witness passed to `SplitSurj.toParam` gives `Param42a.Rel S N`, with map `g` and reverse map `f`. A proof-goal reduction from `P` to `Q` requires evidence in the direction `Q → P`. [Trocq conversions](../vendor/trocq/std/Common.v) · [Domain and codomain regressions](../Tests/Integration/MathematicalStructures.v)

## Negation of a dependent product

For `A : HProp` and `B : A → HProp`, `sigma_prop A B : HProp` packages the dependent sum with its proof of propositionality. Rewriting along `sigma_eq_type` changes the equality of pairs into the type of compatible component equalities. The resulting witness computes to the inverse map applied to the base path and the path in the target fiber. Given `Y : HProp` and `m : SplitMono X Y`, `split_mono_to_qinvmap` reuses both maps and the unit and fills the counit with `HProp.witness Y`.

`negated_pi_eq_sigma_of_negations A B` is the univalence path from `¬ (∏ x : A, B x)` to `∑ x : A, ¬ (B x)`. The proof applies this construction to `negated_pi_split_mono A B` with target proposition `sigma_prop A (λ x ↦ ¬ (B x))`. Both maps of its companion `negated_pi_eq_sigma_of_negations_equiv` compute to those of the split monomorphism. [Proof and companion](../Foundation/Logic.v) · [Computation checks](../Tests/Integration/MathematicalStructures.v)

## Relation witnesses

For a map `f : A → B`, `function_relation f x y` computes to `f x = y`. For sets, this expresses that the ordered pair `(x,y)` belongs to the graph of the function. For arbitrary types, a witness is a path in `B`. The total space `FunctionGraph f := RelatedPair (function_relation f)` stores an argument, a value and such a witness. The domain and codomain universes are independent, and the total space fits in their maximum.

For `R : Relation A B`, the constructor `RelatedPair.make R x y w` bundles two endpoints with `w : R x y`. The type `RelatedPair.pred R x y` computes to `R x y`, and `RelatedPair.witness` projects the stored witness. For `R : EndoRelation A`, `EndoRelatedPair R` is the type of generating arrows of the free equality groupoid. The fiber at `x,y` is the generated type `EndoRelatedPair.pred R x y`, which reduces to `R x y`. [Related pairs](../Foundation/Quiver.v) · [Quiver realization](../Foundation/FreeEqualityGroupoid.v)

For an endorelation `R : EndoRelation A`, the carrier `A` is an implicit parameter of each relation bundle. For the single-law bundles, `S.pred R` gives the law and `S.witness` recovers the proof stored with the relation. For example, `SymmetricRelation.witness s x y p` reverses the edge `p`.

| Law | Bundle |
| --- | --- |
| Reflexivity, irreflexivity | `ReflexiveRelation`, `IrreflexiveRelation` |
| Left, right and two-sided quasi-reflexivity | `LeftQuasiReflexiveRelation`, `RightQuasiReflexiveRelation`, `QuasiReflexiveRelation` |
| Coreflexivity, bireflexivity | `CoreflexiveRelation`, `BireflexiveRelation` |
| Symmetry, asymmetry, antisymmetry | `SymmetricRelation`, `AsymmetricRelation`, `AntisymmetricRelation` |
| Transitivity, antitransitivity | `TransitiveRelation`, `AntitransitiveRelation` |
| Density, mere density | `DenseRelation`, `MerelyDenseRelation` |
| Transitive incomparability | `TransitiveIncomparabilityRelation` |
| Semiconnexity, connexity, cotransitivity | `SemiconnexRelation`, `ConnexRelation`, `CotransitiveRelation` |

`EquivalenceRelation.relation_pred R` contains the three laws for a fixed relation as a nested pair `(reflexivity, (symmetry, transitivity))`. For a bundled equivalence relation, the projections are `EquivalenceRelation.reflexivity`, `EquivalenceRelation.symmetry` and `EquivalenceRelation.transitivity`. On `equality_equivalence_relation A`, these compute to path reflexivity, inversion and concatenation. [Definitions](../Foundation/Relation.v)

For any type-valued `R : EndoRelation A`, irreflexivity, asymmetry, and antitransitivity are propositions. The lemmas are `irreflexivity_is_prop`, `asymmetry_is_prop`, and `antitransitivity_is_prop`. Irreflexivity is a negation. The other two laws are families of negations, so function extensionality identifies any two witnesses. [Relation laws](../Foundation/Relation.v)

For any family `P : X → Type`, the theorem `prop_valued_pi_is_prop` gives `is_prop (∏ x, P x)` from `∏ x, is_prop (P x)`. For `R : A → A → HProp`, it gives the propositionality of reflexivity, left and right quasi-reflexivity, two-sided quasi-reflexivity, symmetry, and transitivity. The three equivalence-relation laws for fixed `R` form a proposition by `equivalence_relation_laws_are_prop`. [Dependent products of propositions](../Foundation/Logic.v)

Dependent products of sets are sets by `forall_is_set@{i j s w}`. The domain and fibers may lie in independent universes `i` and `j`. Any `s` above or equal to both supports the product, and `s < w` suffices for function extensionality. [Dependent products of sets](../Foundation/Quotient.v)

For an HProp-valued relation on any carrier, coreflexivity, bireflexivity, and antisymmetry are propositions. Given coreflexivity and an edge from `x` to `y`, equality elimination recovers every equality `x = y` from evidence in the proposition `R x y`. Hence `x = y` is itself a proposition. For antisymmetry, apply coreflexivity to the relation `R x y × R y x`. To compare two bireflexivity witnesses at `x` and `y`, their forward maps agree because `R x y` is a proposition. Their reverse maps agree by coreflexivity. `Sig.eq_of_lift` combines the two equalities into equality of the implication pairs. [Relation proofs](../Foundation/Relation.v)

Density retains the intermediate point in a dependent sum. For the total relation on `Two`, choosing either point as a constant midpoint gives distinct density witnesses. [Checked counterexample](../Tests/Integration/MathematicalStructures.v)

Mere density truncates the midpoint separately for each edge. For any type-valued `R`, the law `MerelyDenseRelation.pred R` is `∏ x z, R x z → PropTrunc (∑ y, R x y × R y z)`. Its witnesses agree by function extensionality and propositionality of the truncated sum. A chosen midpoint gives mere density via `ptr`. If the full midpoint type is a proposition for each edge, `density_eq_mere_density` identifies the two laws. [Direct proof](../Foundation/Relation.v) · [Mere density and truncation](../Foundation/PropositionalTruncation.v)

| Hypotheses on a type-valued relation | Consequence |
| --- | --- |
| Left or right quasi-reflexivity | Witnessed density, using the source or target as midpoint. Reflexivity gives the source midpoint in `reflexivity_implies_density`. |
| Symmetry and transitivity | `symmetry_and_transitivity_imply_quasi_reflexivity` gives both endpoint loops by composing an edge with its reverse in each order. |
| Coreflexivity | Transitivity. Coreflexivity is also logically equivalent to the conjunction of symmetry and antisymmetry. |
| Asymmetry | Logically equivalent to the conjunction of irreflexivity and antisymmetry. |
| Antitransitivity | Irreflexivity, by composing a loop with itself. In a merely dense relation, antitransitivity is equivalent to every edge type being empty. |

For an HProp-valued relation, mere density gives the inclusion of `R` in `rel_comp R R`. Transitivity gives the opposite inclusion by eliminating the truncated midpoint into the proposition `R x z`. Thus the two laws together are equivalent in the logical sense to `rel_comp R R = R`. [Relation laws](../Foundation/Relation.v) · [Composition theorem](../Foundation/RelationalComposition.v)

Given `a : AsymmetricRelation.pred R` and a loop `r : R x x`, the map `asymmetry_implies_irreflexivity R` yields a contradiction by applying `a x x r r`. Its fibers are propositions. The loop-free two-cycle on two points is irreflexive and has arrows in both directions, ruling out a section in general.

With `t : TransitiveRelation.pred R`, the inverse sends an irreflexivity witness `i` and opposing edges `r : R x y`, `s : R y x` to `i (x, t x y x r s)`. The two maps form `transitive_asymmetry_eq_irreflexivity_equiv R t`. Univalence identifies the witness types via `transitive_asymmetry_eq_irreflexivity R t`. [Computation checks and counterexample](../Tests/Integration/MathematicalStructures.v)

### Incomparability

Write $x \parallel y$ for `incomparable R x y`, the pair of refutations of $R(x,y)$ and $R(y,x)$. Incomparability is symmetric and proposition-valued for every type-valued relation. The bundle `TransitiveIncomparabilityRelation` stores the original relation $R$. Its generated `.pred R` is the proposition $\prod_{x,y,z:A}(x\parallel y)\to(y\parallel z)\to(x\parallel z)$. Incomparability is reflexive exactly when $R$ is irreflexive. Together with transitive incomparability, this gives all three equivalence-relation laws, as expressed by `incomparability_equivalence_laws_eq_irreflexivity_and_transitive_incomparability`. [Definitions and characterizations](../Foundation/Relation.v)

Negative transitivity of $R$ means that the relation $\neg R(x,y)$ is transitive. It always implies transitive incomparability. When $R$ is transitive, `transitive_incomparability_eq_negative_transitivity` identifies the two law types constructively. For a strict partial order in classical order theory, this is the strict weak order condition. A three-point order with just $a<c$ has $a\parallel b$ and $b\parallel c$, while $a$ and $c$ are comparable. [Checked three-point examples](../Tests/Integration/MathematicalStructures.v) · [Strict weak orders, §5, Proposition 2](https://cse.buffalo.edu/~chomicki/papers-is06.pdf#page=11)

### Comparing pairs

`SemiconnexRelation.pred R` allows $R(x,y)\lor R(y,x)\lor x=y$. `ConnexRelation.pred R` requires $R(x,y)\lor R(y,x)$ for every pair. Here $\lor$ is propositional truncation of the sum, so each law is a proposition even for type-valued edges. For proposition-valued $R$, `connexity_eq_semiconnexity_and_reflexivity` identifies connexity with semiconnexity together with reflexivity. Strict $<$ on two elements separates the laws. On a set with an irreflexive semiconnex relation, `incomparability_eq_equality` identifies $x\parallel_R y$ with $x=y$. [Comparison laws](../Foundation/RelationalComposition.v) · [Two-element examples](../Tests/Integration/MathematicalStructures.v) · [Yamada and Dubut, §2.4](https://isa-afp.org/browser_info/current/AFP/Complete_Non_Orders/Binary_Relations.html#Binary_Relations.connex_iff_semiconnex_reflexive%7Cfact)

`CotransitiveRelation.pred R` expresses $R(x,z)\Rightarrow R(x,y)\lor R(y,z)$ for every intermediate $y$. It implies negative transitivity constructively. The reverse implication, `negative_transitivity_implies_cotransitivity`, applies the foundation’s `dne` to the proposition that at least one of the two relations holds. [Cotransitivity](../Foundation/RelationalComposition.v)
