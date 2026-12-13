(** * The type of decidable propositions *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/DProp.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export Decidability Propositions.
From HoTTM.Mathematics Require Import UnivalentFamilies.

Prod Inductive DecidableProp := {
  dec_carrier : Type;
  dec_carrier_prop : ∏ x y : dec_carrier, x = y;
  dec_value : decidable dec_carrier
}.
Export DecidableProp (DecidableProp(..), dec_carrier_pred, dec_carrier_prop_pred).
Notation dec_carrier := DecidableProp.dec_carrier (only parsing).
Notation dec_carrier_prop := DecidableProp.dec_carrier_prop (only parsing).
Notation dec_value := DecidableProp.dec_value (only parsing).

Definition true_prop : DecidableProp :=
  {| dec_carrier := 1; dec_carrier_prop := λ x y ↦ ((one_contr.2 x)⁻¹ · one_contr.2 y)%_eq;
     dec_value := Sum.inl One.pt |}.

Definition false_prop : DecidableProp :=
  {| dec_carrier := 0; dec_carrier_prop := λ x ↦ match x with end; dec_value := Sum.inr (id 0) |}.

Definition dec_bool (P : DecidableProp) : 2 :=
  match dec_value P with Sum.inl _ => 1_2 | Sum.inr _ => 0_2 end.

Definition bool_prop (b : 2) : DecidableProp :=
  match b with 1_2 => true_prop | 0_2 => false_prop end.

Definition dec_bundle_sig :
  DecidableProp ≃ (∑ A : Type, ∑ h : (∏ x y : A, x = y), decidable A).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s : DecidableProp ↦ (dec_carrier s, (dec_carrier_prop s, dec_value s));
    QuasiInvertibleMap.inv := λ w : ∑ A : Type, ∑ h : (∏ x y : A, x = y), decidable A ↦
      Build_DecidableProp w.1 w.2.1 w.2.2; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [A h d]. exact (refl _).
  - intros [A [h d]]. exact (refl _).
Defined.

Definition dec_bundle_paths (P Q : DecidableProp) : (P = Q) ≃ (dec_carrier P = dec_carrier Q).
Proof.
  apply (equiv_compose (equiv_ap_equiv dec_bundle_sig P Q)).
  apply sigma_subtype_paths. intros A [h d] [k e].
  exact (ap (λ r ↦ (r, d)) ((Logic.hProp.witness (Logic.hPropEq_is_hProp _)) h k) · ap (Sig.pair k) (decidable_prop_unique k d e))%_eq.
Defined.

Definition dec_prop_path (P Q : DecidableProp) (p : dec_carrier P = dec_carrier Q) : P = Q.
Proof.
  revert P Q p. intros [A h d] [B k e] p. cbn in p.
  revert h d k e.
  elim p using eq_rect.
  clear A B p.
  intros x.
  intros h d k e.
  exact (ap (λ r ↦ Build_DecidableProp _ r d) ((Logic.hProp.witness (Logic.hPropEq_is_hProp _)) h k) ·
         ap (Build_DecidableProp _ k) (decidable_prop_unique k d e))%_eq.
Defined.

Definition dec_prop_set : truncated (trunc_index_S (trunc_index_S minus_two)) DecidableProp.
Proof.
  intros P Q. apply (truncated_equiv _ (equiv_inverse (dec_bundle_paths P Q))).
  apply truncated_universe_paths. exact (paths_contr_of_prop (dec_carrier_prop Q)).
Defined.

Definition dec_prop_bool_equiv : DecidableProp ≃ 2.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := dec_bool; QuasiInvertibleMap.inv := bool_prop; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [A h d]. revert d. intros [a|n]; apply dec_prop_path.
    + exact (ua (equiv_inhabited_prop_one h a)).
    + exact (ua (equiv_empty n)).
  - intros [|]; exact (refl _).
Defined.

Definition dec_prop_and (P Q : DecidableProp) : DecidableProp.
Proof.
  refine '{| dec_carrier := dec_carrier P × dec_carrier Q; dec_carrier_prop := _; dec_value := _ |}.
  - intros [p q] [r s]. exact (ap (λ t ↦ (t, q)) (dec_carrier_prop P p r) ·
      ap (Sig.pair r) (dec_carrier_prop Q q s))%_eq.
  - elim (dec_value P) using Sum.Sum_rect.
    + intro p. elim (dec_value Q) using Sum.Sum_rect.
      * intro q. exact (Sum.inl (p, q)).
      * intro nq. exact (Sum.inr (λ u ↦ nq u.2)).
    + intro np. exact (Sum.inr (λ u ↦ np u.1)).
Defined.

(** A disjunction of decidable propositions can select the left summand
    whenever it is inhabited. The elimination and introduction maps below
    give its propositional disjunction property without a truncation HIT. *)

Definition dec_prop_or (P Q : DecidableProp) : DecidableProp :=
  match dec_value P with Sum.inl _ => P | Sum.inr _ => Q end.

Definition dec_prop_imp (P Q : DecidableProp) : DecidableProp.
Proof.
  refine '{| dec_carrier := dec_carrier P → dec_carrier Q;
    dec_carrier_prop := λ f g ↦ funext_equiv _ _ (λ x ↦ dec_carrier_prop Q (f x) (g x)); dec_value := _ |}.
  elim (dec_value Q) using Sum.Sum_rect > [ intro q | intro nq ].
  - exact (Sum.inl (λ _ ↦ q)).
  - elim (dec_value P) using Sum.Sum_rect > [ intro p | intro np ].
    + exact (Sum.inr (λ f ↦ nq (f p))).
    + exact (Sum.inl (λ p ↦ match np p with end)).
Defined.

Definition dec_prop_not (P : DecidableProp) := dec_prop_imp P false_prop.

Definition dec_or_left (P Q : DecidableProp) : dec_carrier P → dec_carrier (dec_prop_or P Q).
Proof.
  unfold dec_prop_or. elim (dec_value P) using Sum.Sum_rect > [ intro p | intro n ].
  exact (id _).
  intro p.
  elim (n p) using Zero_rect.
Defined.

Definition dec_or_right (P Q : DecidableProp) : dec_carrier Q → dec_carrier (dec_prop_or P Q).
Proof.
  unfold dec_prop_or. elim (dec_value P) using Sum.Sum_rect > [ intro p | intro n ]. exact (λ _ ↦ p). exact (id _).
Defined.

Definition dec_or_elim (P Q : DecidableProp) (R : Type) (f : dec_carrier P → R) (g : dec_carrier Q → R) :
  dec_carrier (dec_prop_or P Q) → R :=
  match dec_value P as d return dec_carrier (match d with Sum.inl _ => P | Sum.inr _ => Q end) → R
  with Sum.inl _ => f | Sum.inr _ => g end.

Definition dec_carrier_decision {A : Type} (h : ∏ x y : A, x = y) (d : decidable A) :
  A = match d with Sum.inl _ => 1 | Sum.inr _ => 0 end.
Proof.
  elim d using Sum.Sum_rect > [ intro a | intro n ]. exact (ua (equiv_inhabited_prop_one h a)). exact (ua (equiv_empty n)).
Defined.
