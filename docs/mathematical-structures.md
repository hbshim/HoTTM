# Mathematical structures in HoTTM

## Naming a Sigma bundle

Use a flat `Prod Inductive` when a Sigma bundle denotes a named mathematical structure. Put each map, witness, and coherence path in its own field. The constructor accepts those fields directly, and the predicate generator reads the checked field types. A dependent pair such as `∑ x : A, ¬ (B x)` still uses an ordinary Sigma because it expresses a witness and its fiber. [Project guidelines](../AGENTS.md) · [Predicate generation and supported inductives](derive-predicates.md)

### Inverse structures

For `f : A → B` and `g : B → A`, HoTTM writes `unit f g` for `id A ∼ g ∘ f` and `counit f g` for `f ∘ g ∼ id B`. The fixed-map structures take `f` as a parameter. The bundled structures store it as their first field.

| Structure | Constructor fields in order |
| --- | --- |
| `LeftInverse f` | `linv`, `islinv` |
| `RightInverse f` | `rinv`, `isrinv` |
| `QuasiInverse f` | `qinv`, `islqinv`, `isrqinv` |
| `SplitMono A B` | `smono_map`, `smono_inv`, `smono_unit` |
| `SplitEpi A B` | `sepi_map`, `sepi_inv`, `sepi_counit` |
| `QInvMap A B` | `qim_map`, `qim_inv`, `qim_unit`, `qim_counit` |

For `A : Type@{u}` and `B : Type@{v}`, all three bundled structures live in `Type@{max(u,v)}`. Every term argument in the following generated families is explicit. A completion that packages a remaining map and its laws in a Sigma has a result universe bounding both `u` and `v`. Here `eta : unit f g` and `eps : counit f g`. Fixing either law of a two-sided structure leaves the other law to supply. Fixing both maps of a one-sided structure exposes the admissible type of its sole law. [Kernel reduction tests](../Tests/Integration/InverseStructures.v)

| Application | Definitional reduction |
| --- | --- |
| `qim_map_pred A B f` | `∑ g : B → A, unit f g × counit f g` |
| `qim_inv_pred A B g` | `∑ f : A → B, unit f g × counit f g` |
| `qim_unit_pred A B f g eta`, `islqinv_pred A B f g eta` | `counit f g` |
| `QInvMap.pred A B f g eps`, `isrqinv_pred A B f g eps` | `unit f g` |
| `smono_map_pred A B f` | `∑ g : B → A, unit f g` |
| `smono_inv_pred A B g` | `∑ f : A → B, unit f g` |
| `SplitMono.pred A B f g`, `linv_pred A B f g`, `islinv_pred A B f g` | `unit f g` |
| `sepi_map_pred A B f` | `∑ g : B → A, counit f g` |
| `sepi_inv_pred A B g` | `∑ f : A → B, counit f g` |
| `SplitEpi.pred A B f g`, `rinv_pred A B f g`, `isrinv_pred A B f g` | `counit f g` |
| `qinv_pred A B f g` | `unit f g × counit f g` |

Use `split_mono_left_inverse`, `split_epi_right_inverse`, and `qinvmap_quasi_inverse` to recover witnesses for a fixed map. The corresponding bundling functions are `split_mono_of_left_inverse`, `split_epi_of_right_inverse`, and `qinvmap_of_quasi_inverse`. The former Sigma representation of `QInvMap` has a different inductive head. Convert explicitly with `qinvmap_to_sigma` and `sigma_to_qinvmap`. Both round trips have structural path proofs by constructor elimination. The existing `iff_sigma_qinv_equiv` accepts the Sigma at the Trocq boundary. [Definitions and round trips](../Foundation/Homotopy.v)

`split_mono_to_epi` and `split_epi_to_mono` exchange the maps and reverse the stored paths pointwise. Reversing twice gives back the original homotopy by path involution and function extensionality. These round trips establish `split_mono_epi_equiv : SplitMono A B ≃ SplitEpi B A`. Separately, `qinvmap_to_equiv` adjointifies quasi-inverse data, retaining both maps by reduction and supplying the triangle law. `equiv_to_qinvmap` forgets that coherence. [Duality and adjointification](../Foundation/Equivalence.v)

## Paths in a dependent sum

For `w v : ∑ x : A, B x`, the core exports

```rocq
sig_eq w v : (w = v) = (∑ p : w.1 = v.1, transport P p w.2 = v.2)
```

`sig_eq w v` is `ua (equiv_sig_eq w v)`. Path induction constructs both maps and their inverse laws before function extensionality. The forward map takes `refl w` to `(refl w.1, refl w.2)`. The inverse takes `(refl x, q)` between pairs over `x` to `ap (Sig.pair x) q`. Both computations hold by `refl`. The existing axiom `ua_counit` identifies `idtoequiv (sig_eq w v)` with the original equivalence. [Core definitions](../Foundation/Equivalence.v)

On a goal `w = v`, the Ltac2 tactic `sig_eq_elim.` asks for the component pair and transports it back along `(sig_eq w v)⁻¹%_eq`. This is available in the core. During the Trocq build, `map4_unique` uses this tactic and `row_contracts` uses `eqvInv (equiv_sig_eq _ _)` to keep its row contraction axiom-free. After importing the bridge, `trocq_path (sig_eq w v) using (equiv_sig_eq w v).` performs the same goal transformation with the computational inverse map. [Trocq consumers](../vendor/trocq/std/RelPaths.v) · [Regression examples](../Tests/Trocq/PathTactic.v)

## Contractible types and canonical maps

`HoTTM.Foundation.Homotopy` declares `Prod Inductive Contr`. Given `A : Type`, `a : A`, and `h : ∏ x : A, a = x`, the constructor is `Build_Contr A a h`. Its projections `contr`, `contr_base`, and `iscontr` compute to `A`, `a`, and `h`. The carrier coercion allows a package to be used as a type.

The generated `contr_pred A` reduces to `∑ a : A, ∏ x : A, a = x`. Both `contr_base_pred A a` and `Contr.pred A a` reduce to `∏ x : A, a = x`. Use either of these explicit families where a caller previously used `contraction A a`. The command is available from `BasicTypes` onward. [Declaration](../Foundation/Homotopy.v) · [Use in weak function extensionality](../Foundation/Equivalence.v)

| Contractible space in `HoTTM.Foundation.Logic` | Center map | Computation |
| --- | --- | --- |
| `InitialMap A : Contr` | `initial_to A : 0 → A` | `initial_to A z` reduces to empty elimination on `z`. |
| `TerminalMap A : Contr` | `terminal_to A : A → 1` | `terminal_to A x` reduces to `One.pt`. |

For any `f : 0 → A`, `iscontr (InitialMap A) f` proves `initial_to A = f`. The terminal space supplies the analogous uniqueness proof. Use the named centers to apply these functions. [Definitions](../Foundation/Logic.v)

## Propositions

`HoTTM.Foundation.Logic` exports the cumulative inductive `hProp@{u} : Type@{u+1}`. Construct a proposition with `Build_hProp A p`, where `A : Type@{u}` and `p : hProp.pred A`. The transparent projections take the package explicitly. `hprop P` returns its carrier in `Type@{u}`, and `isprop P` has type `∏ x y : hprop P, x = y`. On a constructor they reduce to `A` and `p`.

`Prod Inductive hProp` generates `hProp.hprop_pred A`, the data needed to complete the carrier, and `hProp.pred A`, the declared type of the witness. Both reduce to `∏ (x y : A), x = y`. The decidable-equality construction uses `hprop_pred`, and the proofs for `LEM` and `DNE` use `hProp.pred`. Code using the former `isProp A` API can use `hprop_pred A` directly. [Deriving predicates](derive-predicates.md)

The reversible coercion from `hProp` to `Sortclass` uses `hprop`. For `P Q : hProp`, `P = Q` is a path between packages. Write `(P : Type) = (Q : Type)` for a path between carriers. For example, `((¬ 0) : Type)` reduces to `0 → 0`.

## The De Morgan retraction

For `A : hProp`, `B : Type`, and `lem : LEM`, write `N = ¬ (A × B)` and `S = (¬ A) + (¬ B)`. The bundle `e := prop_SumNeg_eq_NegProd lem A B : SplitEpi S N` has map `g := SumNeg_to_NegProd A B`, inverse `f := sepi_inv e`, and counit `g ∘ f ∼ id N`. Its inverse takes `n : N` and then branches on `lem A`. This whole function computes by `refl`. Placing the case split outside the lambda gives the same map by case analysis. The dual `m := split_epi_to_mono e` has the same maps in reversed order and its unit is the inverse of the counit. For `A = B = 0`, an equivalence would identify the two inhabited coproduct tags. The regression derives an inhabitant of `0` from that identification. [Construction](../Foundation/Logic.v) · [Computation and counterexample](../Tests/Integration/MathematicalStructures.v)

`SplitInj.toParam (split_mono_left_inverse m)` gives `Param42b.Rel N S` with graph `f n = s`. Import `Trocq.Trocq` and `HoTTM.Infra.Trocq.Bridge` and pass that relation to `trocq_relation`. In a codomain, it sends `h : X → N` to `f ∘ h`. In a domain, it sends `k : N → X` to `k ∘ g`. Both computations hold by `refl`, and restriction back recovers each map up to homotopy. The dual witness passed to `SplitSurj.toParam` gives `Param42a.Rel S N`, with map `g` and reverse map `f`. A proof-goal reduction from `P` to `Q` requires evidence in the direction `Q → P`. [Trocq conversions](../vendor/trocq/std/Common.v) · [Domain and codomain regressions](../Tests/Integration/MathematicalStructures.v)

## Negation of a dependent product

For `A : hProp` and `B : A → hProp`, `sigma_is_prop A B : hProp` packages the dependent sum with its proof of propositionality. Trocq transfers the Sigma-path goal using `sig_eq` and its equivalence. The resulting witness computes to the inverse map applied to the base path and the path in the target fiber. Given `Y : hProp` and `m : SplitMono X Y`, `split_mono_to_qinvmap` reuses both maps and the unit and fills the counit with `isprop Y`.

`prop_NegPi_eq_SigmaNeg lem A B` is the univalence path from `¬ (∏ x : A, B x)` to `∑ x : A, ¬ (B x)`. The proof applies this construction to `negPi_sigmaNeg_split_mono lem A B` with target proposition `sigma_is_prop A (λ x ↦ ¬ (B x))`. Both maps of its companion `prop_NegPi_eq_SigmaNeg_equiv` compute to those of the split monomorphism. [Proof and companion](../Foundation/Logic.v) · [Computation checks](../Tests/Integration/MathematicalStructures.v)

## Relation witnesses

For `R : Relation A B`, the constructor `rel_pair.make A B R x y w` bundles two endpoints with `w : R x y`. The type `rel_pair.pred A B R x y` computes to `R x y`, and `rel_pair.witness` projects the stored witness. For an endorelation, `rel_hom R` supplies these pairs as generating arrows of the free equality groupoid. [Related pairs](../Foundation/Relation.v) · [Graph realization](../Foundation/FreeEqGrpd.v)

For an endorelation `R : Relation A A`, each bundle `S` below stores the carrier, the relation and one law. Its generated `S.pred A R` computes to the named law applied to `R`. The projection reads the stored proof from a bundle.

| Law on `R` | Bundle `S` | Proof projection in `S` |
| --- | --- | --- |
| `reflexive` | `Reflexive_Relation` | `witness` |
| `irreflexive` | `Irreflexive_Relation` | `irreflexivity` |
| `left_quasi_reflexive` | `Left_Quasi_Reflexive_Relation` | `left_quasi_reflexivity` |
| `right_quasi_reflexive` | `Right_Quasi_Reflexive_Relation` | `right_quasi_reflexivity` |
| `quasi_reflexive` | `Quasi_Reflexive_Relation` | `quasireflexivity` |
| `coreflexive` | `CoReflexive_Relation` | `coreflexivity` |
| `bireflexive` | `BiReflexive_Relation` | `bireflexivity` |
| `symmetric` | `Symmetric_Relation` | `symmetricity` |
| `assymetric` | `Assymetric_Relation` | `assymetricity` |
| `antisymmetric` | `Antisymmetric_Relation` | `antisymmetricity` |
| `transitive` | `Transitive_Relation` | `transitivity` |
| `antitransitive` | `AntiTransitive_Relation` | `antitransitivity` |
| `dense` | `Dense_Relation` | `density` |

For example, `Reflexive_Relation.pred A R` is `∏ x : A, R x x`. The bundle `Relation.Eq A` has carrier `A`, relation `@eq A`, and witness `refl`. For a universe, `Reflexive_Relation.relation (Relation.Eq Type) X Y` computes to the equality of the types `X` and `Y`. Bundled irreflexivity uses `¬ (∑ x : A, R x x)`. The fixed-relation structure below stores `∏ x : A, ¬ (R x x)`. [Definitions](../Foundation/Relation.v) · [Computation checks](../Tests/Integration/MathematicalStructures.v)

The standalone names `co_reflexive` and `bi_reflexive` became `coreflexive` and `bireflexive`. For a bundled symmetric relation `s`, use `Symmetric_Relation.symmetricity s x y p` to reverse `p`.

`HoTTM.Foundation.Relation` exports the following inductives for a relation `R : A → A → Type`. Each constructor takes `R` followed by the data shown. Each projection infers `A` and `R` from its explicit witness.

| Inductive | Constructor | Projection on witness `w` and its result |
| --- | --- | --- |
| `Reflexive` | `Build_Reflexive` | `reflexivity w : ∏ x, R x x` |
| `Irreflexive` | `Build_Irreflexive` | `irreflexivity w : ∏ x, ¬ (R x x)` |
| `LeftQuasiReflexive` | `Build_LeftQuasiReflexive` | `left_quasi_reflexivity w : ∏ x, (∑ y, R x y) → R x x` |
| `RightQuasiReflexive` | `Build_RightQuasiReflexive` | `right_quasi_reflexivity w : ∏ y, (∑ x, R x y) → R y y` |
| `QuasiReflexive` | `Build_QuasiReflexive` | `quasi_reflexivity w : ∏ x y, R x y → (R x x) × (R y y)` |
| `CoReflexive` | `Build_CoReflexive` | `coreflexivity w : ∏ x y, R x y → x = y` |
| `BiReflexive` | `Build_BiReflexive` | `bireflexivity w : ∏ x y, (x = y) ↔ (R x y)` |
| `Symmetric` | `Build_Symmetric` | `symmetricity w : ∏ x y, R x y → R y x` |
| `Transitive` | `Build_Transitive` | `transitivity w : ∏ x y z, R x y → R y z → R x z` |
| `Equivalence` | `Build_Equivalence` | `eqv_refl w : Reflexive R`, `eqv_sym w : Symmetric R`, `eqv_trans w : Transitive R` |

Use constructor applications and ordinary projection functions for these relation witnesses. Where instance search supplied a witness, pass the witness or project it from an equivalence. For example, `reflexivity (eqv_refl e) x` gives `R x x` for `e : Equivalence R`. The existing `Refl_is_QRefl` coercion computes a quasi-reflexive witness from a reflexive one. Both conversions between quasi-reflexivity and its left and right components are transparent.

Run `make -j8 integration` in the pinned shell to check projection reduction, the two coercions, and the maps selected by Trocq for `eq_zero_not_one`. [Live computation checks](../Tests/Integration/MathematicalStructures.v)
