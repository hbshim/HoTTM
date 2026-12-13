(** * The universe of truncated types *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/TruncType.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export UnivalentFamilies.
From HoTTM.Mathematics Require Import Propositions.

Prod Inductive TruncatedType@{u |} (n : trunc_index@{Set}) := {
  carrier : Type@{u};
  witness : truncated n carrier
}.
Export TruncatedType (TruncatedType(..)).
Arguments TruncatedType.carrier {n} _.
Arguments TruncatedType.witness {n} _.

Definition truncated_type_sigma_equiv (n : trunc_index@{Set}) :
  TruncatedType n ≃ (∑ A : Type, truncated n A).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ (TruncatedType.carrier s, TruncatedType.witness s);
    QuasiInvertibleMap.inverse := λ p ↦ Build_TruncatedType n p.1 p.2; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [A h]. exact (refl _).
  - intros [A h]. exact (refl _).
Defined.

Definition truncated_type_eq_equiv {n : trunc_index@{Set}} (S T : TruncatedType n) :
  (S = T) ≃ (TruncatedType.carrier S = TruncatedType.carrier T) :=
  equiv_compose (equiv_ap_equiv (truncated_type_sigma_equiv n) S T)
    (subtype_eq_equiv (truncated_witness_unique n) _ _).

Definition trunc_eq_projection {n} {S T : TruncatedType n} (p : S = T) :
  truncated_type_eq_equiv S T p = ap TruncatedType.carrier p.
Proof.
  elim p using eq_rect. clear S T p. intros Z. revert Z. intros [T h]. exact (refl _).
Defined.

Definition trunc_type_univalence {n : trunc_index@{Set}} (S T : TruncatedType n) :
  (S = T) ≃ (TruncatedType.carrier S ≃ TruncatedType.carrier T) :=
  equiv_compose (truncated_type_eq_equiv S T) (univalence_equiv _ _).

Definition trunc_eq_identity {n} (S : TruncatedType n) :
  Equiv.inverse (trunc_type_univalence S S) (id_equiv (TruncatedType.carrier S)) = refl S.
Proof.
  apply (equiv_injective (truncated_type_eq_equiv S S)).
  exact (Equiv.counit (truncated_type_eq_equiv S S) _ · ua_id_equiv _ · (trunc_eq_projection (refl S))⁻¹)%_eq.
Defined.

Definition trunc_eq_carrier {n} {S T : TruncatedType n} (e : TruncatedType.carrier S ≃ TruncatedType.carrier T) :
  ap TruncatedType.carrier (Equiv.inverse (trunc_type_univalence S T) e) = ua e :=
  ((trunc_eq_projection _)⁻¹ · Equiv.counit (truncated_type_eq_equiv S T) (ua e))%_eq.

Definition trunc_eq_inverse {n} (S T : TruncatedType n) (e : TruncatedType.carrier S ≃ TruncatedType.carrier T) :
  Equiv.inverse (trunc_type_univalence T S) (equiv_inverse e) = (Equiv.inverse (trunc_type_univalence S T) e)⁻¹%_eq.
Proof.
  apply (equiv_injective (truncated_type_eq_equiv T S)).
  exact (Equiv.counit (truncated_type_eq_equiv T S) _ · ua_inverse e ·
    (ap Eq.inv (trunc_eq_carrier e))⁻¹ · (ap_inv TruncatedType.carrier _)⁻¹ · (trunc_eq_projection _)⁻¹)%_eq.
Defined.

Definition trunc_eq_compose {n} (R S T : TruncatedType n) (e : TruncatedType.carrier R ≃ TruncatedType.carrier S)
  (d : TruncatedType.carrier S ≃ TruncatedType.carrier T) :
  Equiv.inverse (trunc_type_univalence R T) (equiv_compose e d) =
    (Equiv.inverse (trunc_type_univalence R S) e · Equiv.inverse (trunc_type_univalence S T) d)%_eq.
Proof.
  apply (equiv_injective (truncated_type_eq_equiv R T)).
  exact (Equiv.counit (truncated_type_eq_equiv R T) _ · ua_compose e d ·
    (horizontal_eq_composition (trunc_eq_carrier e) (trunc_eq_carrier d))⁻¹ ·
    (ap_concat TruncatedType.carrier _ _)⁻¹ · (trunc_eq_projection _)⁻¹)%_eq.
Defined.

Definition universe_truncated_types (n : trunc_index@{Set}) :
  truncated (trunc_index_S n) (TruncatedType n).
Proof.
  intros S T. apply (truncated_equiv n (equiv_inverse (trunc_type_univalence S T))).
  revert n S T. intros [|m] S T.
  - pose (c := TruncatedType.witness T).
    refine '(equiv_contr_contr (TruncatedType.witness S) c, _). intro e.
    apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (funext_equiv _ _ (λ x ↦ c.2 (e x))).
  - exact (truncated_equiv_space m (TruncatedType.witness T)).
Defined.

Definition prop_extremes (P U F : TruncatedType (trunc_index_S minus_two))
  (unit_carrier : TruncatedType.carrier U ≃ 1) (empty_carrier : TruncatedType.carrier F ≃ 0) :
  ((P = U → 0) × (P = F → 0)) → 0.
Proof.
  intros [nu nf]. apply nf. apply (Equiv.inverse (trunc_type_univalence P F)).
  refine '(equiv_compose (equiv_empty _) (equiv_inverse empty_carrier)).
  intro p. apply nu. apply (Equiv.inverse (trunc_type_univalence P U)).
  exact (equiv_compose (equiv_inhabited_prop_one (prop_of_eq_contr (TruncatedType.witness P)) p)
    (equiv_inverse unit_carrier)).
Defined.

Definition prop_map_constant_at {A : Type} (f : TruncatedType (trunc_index_S minus_two) → A)
  (U F : TruncatedType (trunc_index_S minus_two)) (u : TruncatedType.carrier U ≃ 1) (z : TruncatedType.carrier F ≃ 0)
  (s : ∏ P Q, ((f P = f Q → 0) → 0) → f P = f Q) (p : f U = f F)
  (P : TruncatedType (trunc_index_S minus_two)) : f P = f U :=
  s P U (λ n ↦ prop_extremes P U F u z (λ q ↦ n (ap f q), λ q ↦ n (ap f q · p⁻¹)%_eq)).

Definition prop_family_double_negation (D : TruncatedType (trunc_index_S minus_two) → Type)
  (U F P : TruncatedType (trunc_index_S minus_two)) (u : TruncatedType.carrier U ≃ 1) (z : TruncatedType.carrier F ≃ 0)
  (a : D U) (b : D F) : (D P → 0) → 0 :=
  λ n ↦ prop_extremes P U F u z (λ q ↦ n (transport D q⁻¹%_eq a),
                                   λ q ↦ n (transport D q⁻¹%_eq b)).
