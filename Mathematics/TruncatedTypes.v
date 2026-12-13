(** * The universe of truncated types *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/TruncType.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export UnivalentFamilies.
From HoTTM.Mathematics Require Import Propositions.

Prod Inductive TruncatedType@{u |} (n : trunc_index@{Set}) := {
  trunc_carrier : Type@{u};
  carrier_truncated : truncated n trunc_carrier
}.
Export TruncatedType (TruncatedType(..), trunc_carrier_pred).
Notation trunc_carrier := TruncatedType.trunc_carrier (only parsing).
Notation carrier_truncated := TruncatedType.carrier_truncated (only parsing).
Arguments trunc_carrier {n} _.
Arguments carrier_truncated {n} _.

Definition trunc_type_sigma (n : trunc_index@{Set}) :
  TruncatedType n ≃ (∑ A : Type, truncated n A).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ (trunc_carrier s, carrier_truncated s);
    QuasiInvertibleMap.inv := λ p ↦ Build_TruncatedType n p.1 p.2; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [A h]. exact (refl _).
  - intros [A h]. exact (refl _).
Defined.

Definition trunc_type_paths {n : trunc_index@{Set}} (S T : TruncatedType n) :
  (S = T) ≃ (trunc_carrier S = trunc_carrier T) :=
  equiv_compose (equiv_ap_equiv (trunc_type_sigma n) S T)
    (sigma_subtype_paths (truncated_witness_unique n) _ _).

Definition trunc_path_projection {n} {S T : TruncatedType n} (p : S = T) :
  trunc_type_paths S T p = ap trunc_carrier p.
Proof.
  elim p using eq_rect. clear S T p. intros Z. revert Z. intros [T h]. exact (refl _).
Defined.

Definition trunc_type_univalence {n : trunc_index@{Set}} (S T : TruncatedType n) :
  (S = T) ≃ (trunc_carrier S ≃ trunc_carrier T) :=
  equiv_compose (trunc_type_paths S T) (univalence_equiv _ _).

Definition trunc_path_identity {n} (S : TruncatedType n) :
  eqvInv (trunc_type_univalence S S) (id_equiv (trunc_carrier S)) = refl S.
Proof.
  apply (equiv_injective (trunc_type_paths S S)).
  exact (eqvCounit (trunc_type_paths S S) _ · ua_id_equiv _ · (trunc_path_projection (refl S))⁻¹)%_eq.
Defined.

Definition trunc_path_carrier {n} {S T : TruncatedType n} (e : trunc_carrier S ≃ trunc_carrier T) :
  ap trunc_carrier (eqvInv (trunc_type_univalence S T) e) = ua e :=
  ((trunc_path_projection _)⁻¹ · eqvCounit (trunc_type_paths S T) (ua e))%_eq.

Definition trunc_path_inverse {n} (S T : TruncatedType n) (e : trunc_carrier S ≃ trunc_carrier T) :
  eqvInv (trunc_type_univalence T S) (equiv_inverse e) = (eqvInv (trunc_type_univalence S T) e)⁻¹%_eq.
Proof.
  apply (equiv_injective (trunc_type_paths T S)).
  exact (eqvCounit (trunc_type_paths T S) _ · ua_inverse e ·
    (ap Eq.inv (trunc_path_carrier e))⁻¹ · (ap_inv trunc_carrier _)⁻¹ · (trunc_path_projection _)⁻¹)%_eq.
Defined.

Definition trunc_path_compose {n} (R S T : TruncatedType n) (e : trunc_carrier R ≃ trunc_carrier S)
  (d : trunc_carrier S ≃ trunc_carrier T) :
  eqvInv (trunc_type_univalence R T) (equiv_compose e d) =
    (eqvInv (trunc_type_univalence R S) e · eqvInv (trunc_type_univalence S T) d)%_eq.
Proof.
  apply (equiv_injective (trunc_type_paths R T)).
  exact (eqvCounit (trunc_type_paths R T) _ · ua_compose e d ·
    (hz2concat (trunc_path_carrier e) (trunc_path_carrier d))⁻¹ ·
    (ap_concat trunc_carrier _ _)⁻¹ · (trunc_path_projection _)⁻¹)%_eq.
Defined.

Definition universe_truncated_types (n : trunc_index@{Set}) :
  truncated (trunc_index_S n) (TruncatedType n).
Proof.
  intros S T. apply (truncated_equiv n (equiv_inverse (trunc_type_univalence S T))).
  revert n S T. intros [|m] S T.
  - pose (c := carrier_truncated T).
    refine '(equiv_contr_contr (carrier_truncated S) c, _). intro e.
    apply (eqvInv (equiv_map_paths _ _)). exact (funext_equiv _ _ (λ x ↦ c.2 (e x))).
  - exact (truncated_equiv_space m (carrier_truncated T)).
Defined.

Definition prop_extremes (P U F : TruncatedType (trunc_index_S minus_two))
  (unit_carrier : trunc_carrier U ≃ 1) (empty_carrier : trunc_carrier F ≃ 0) :
  ((P = U → 0) × (P = F → 0)) → 0.
Proof.
  intros [nu nf]. apply nf. apply (eqvInv (trunc_type_univalence P F)).
  refine '(equiv_compose (equiv_empty _) (equiv_inverse empty_carrier)).
  intro p. apply nu. apply (eqvInv (trunc_type_univalence P U)).
  exact (equiv_compose (equiv_inhabited_prop_one (prop_of_paths_contr (carrier_truncated P)) p)
    (equiv_inverse unit_carrier)).
Defined.

Definition prop_map_constant_at {A : Type} (f : TruncatedType (trunc_index_S minus_two) → A)
  (U F : TruncatedType (trunc_index_S minus_two)) (u : trunc_carrier U ≃ 1) (z : trunc_carrier F ≃ 0)
  (s : ∏ P Q, ((f P = f Q → 0) → 0) → f P = f Q) (p : f U = f F)
  (P : TruncatedType (trunc_index_S minus_two)) : f P = f U :=
  s P U (λ n ↦ prop_extremes P U F u z (λ q ↦ n (ap f q), λ q ↦ n (ap f q · p⁻¹)%_eq)).

Definition prop_family_double_negation (D : TruncatedType (trunc_index_S minus_two) → Type)
  (U F P : TruncatedType (trunc_index_S minus_two)) (u : trunc_carrier U ≃ 1) (z : trunc_carrier F ≃ 0)
  (a : D U) (b : D F) : (D P → 0) → 0 :=
  λ n ↦ prop_extremes P U F u z (λ q ↦ n (transport D q⁻¹%_eq a),
                                   λ q ↦ n (transport D q⁻¹%_eq b)).
