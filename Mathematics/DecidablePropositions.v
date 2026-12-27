(** * The type of decidable propositions *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/DProp.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export Decidability Propositions.
From HoTTM.Mathematics Require Import UnivalentFamilies.

Prod Inductive DecidableProp :=
  carrier : Type;
  is_prop : ∏ x y : carrier, x = y;
  decision : decidable carrier.
Export DecidableProp (DecidableProp(..)).

Definition true_prop : DecidableProp :=
  DecidableProp.literal {| carrier := 1; is_prop := λ x y ↦ ((one_contr.2 x)⁻¹ · one_contr.2 y)%_eq;
     decision := Sum.inl One.pt |}.

Definition false_prop : DecidableProp :=
  DecidableProp.literal {| carrier := 0; is_prop := λ x ↦ match x with end; decision := Sum.inr (id 0) |}.

Definition dec_bool (P : DecidableProp) : 2 :=
  match DecidableProp.decision P with Sum.inl _ => 1_2 | Sum.inr _ => 0_2 end.

Definition bool_prop (b : 2) : DecidableProp :=
  match b with 1_2 => true_prop | 0_2 => false_prop end.

Definition decidable_prop_sigma_equiv :
  DecidableProp ≃ (∑ A : Type, ∑ h : (∏ x y : A, x = y), decidable A).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ s : DecidableProp ↦ (DecidableProp.carrier s, (DecidableProp.is_prop s, DecidableProp.decision s));
    inverse := λ w : ∑ A : Type, ∑ h : (∏ x y : A, x = y), decidable A ↦
      DecidableProp.literal {| carrier := w.1; is_prop := w.2.1; decision := w.2.2 |}; unit := _; counit := _ |}.
  - intros [A h d]. exact (refl _).
  - intros [A [h d]]. exact (refl _).
Defined.

Definition decidable_prop_eq_equiv (P Q : DecidableProp) : (P = Q) ≃ (DecidableProp.carrier P = DecidableProp.carrier Q).
Proof.
  apply (equiv_compose (equiv_ap_equiv decidable_prop_sigma_equiv P Q)).
  apply subtype_eq_equiv. intros A [h d] [k e].
  exact (ap (λ r ↦ (r, d)) ((Logic.HProp.witness (Logic.propositionality_prop _)) h k) · ap (Sig.pair k) (decidable_prop_unique k d e))%_eq.
Defined.

Definition decidable_prop_eq (P Q : DecidableProp) (p : DecidableProp.carrier P = DecidableProp.carrier Q) : P = Q.
Proof.
  revert P Q p. intros [A h d] [B k e] p. cbn in p.
  revert h d k e.
  elim p using eq_rect.
  clear A B p.
  intros x.
  intros h d k e.
  exact (ap (λ r ↦ DecidableProp.literal {| carrier := _; is_prop := r; decision := d |}) ((Logic.HProp.witness (Logic.propositionality_prop _)) h k) ·
         ap (λ new_decision ↦ DecidableProp.literal
           {| carrier := _;
              is_prop := k;
              decision := new_decision |}) (decidable_prop_unique k d e))%_eq.
Defined.

Definition dec_prop_set : truncated (trunc_index_S (trunc_index_S minus_two)) DecidableProp.
Proof.
  intros P Q. apply (truncated_equiv _ (equiv_inverse (decidable_prop_eq_equiv P Q))).
  apply universe_eq_is_truncated. exact (equality_is_contractible_of_prop (DecidableProp.is_prop Q)).
Defined.

Definition dec_prop_bool_equiv : DecidableProp ≃ 2.
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := dec_bool; inverse := bool_prop; unit := _; counit := _ |}.
  - intros [A h d]. revert d. intros [a|n]; apply decidable_prop_eq.
    + exact (ua (equiv_inhabited_prop_one h a)).
    + exact (ua (equiv_empty n)).
  - intros [|]; exact (refl _).
Defined.

Definition dec_prop_and (P Q : DecidableProp) : DecidableProp.
Proof.
  refine 'DecidableProp.literal {| carrier := DecidableProp.carrier P × DecidableProp.carrier Q; is_prop := _; decision := _ |}.
  - intros [p q] [r s]. exact (ap (λ t ↦ (t, q)) (DecidableProp.is_prop P p r) ·
      ap (Sig.pair r) (DecidableProp.is_prop Q q s))%_eq.
  - elim (DecidableProp.decision P) using Sum.Sum_rect.
    + intro p. elim (DecidableProp.decision Q) using Sum.Sum_rect.
      * intro q. exact (Sum.inl (p, q)).
      * intro nq. exact (Sum.inr (λ u ↦ nq u.2)).
    + intro np. exact (Sum.inr (λ u ↦ np u.1)).
Defined.

(** A disjunction of decidable propositions can select the left summand
    whenever it is inhabited. The elimination and introduction maps below
    give its propositional disjunction property without a truncation HIT. *)

Definition dec_prop_or (P Q : DecidableProp) : DecidableProp :=
  match DecidableProp.decision P with Sum.inl _ => P | Sum.inr _ => Q end.

Definition dec_prop_imp (P Q : DecidableProp) : DecidableProp.
Proof.
  refine 'DecidableProp.literal {| carrier := DecidableProp.carrier P → DecidableProp.carrier Q;
    is_prop := λ f g ↦ funext_equiv _ _ (λ x ↦ DecidableProp.is_prop Q (f x) (g x)); decision := _ |}.
  elim (DecidableProp.decision Q) using Sum.Sum_rect > [ intro q | intro nq ].
  - exact (Sum.inl (λ _ ↦ q)).
  - elim (DecidableProp.decision P) using Sum.Sum_rect > [ intro p | intro np ].
    + exact (Sum.inr (λ f ↦ nq (f p))).
    + exact (Sum.inl (λ p ↦ match np p with end)).
Defined.

Definition dec_prop_not (P : DecidableProp) := dec_prop_imp P false_prop.

Definition dec_or_left (P Q : DecidableProp) : DecidableProp.carrier P → DecidableProp.carrier (dec_prop_or P Q).
Proof.
  unfold dec_prop_or. elim (DecidableProp.decision P) using Sum.Sum_rect > [ intro p | intro n ].
  exact (id _).
  intro p.
  elim (n p) using Zero_rect.
Defined.

Definition dec_or_right (P Q : DecidableProp) : DecidableProp.carrier Q → DecidableProp.carrier (dec_prop_or P Q).
Proof.
  unfold dec_prop_or. elim (DecidableProp.decision P) using Sum.Sum_rect > [ intro p | intro n ]. exact (λ _ ↦ p). exact (id _).
Defined.

Definition dec_or_elim (P Q : DecidableProp) (R : Type) (f : DecidableProp.carrier P → R) (g : DecidableProp.carrier Q → R) :
  DecidableProp.carrier (dec_prop_or P Q) → R :=
  match DecidableProp.decision P as d return DecidableProp.carrier (match d with Sum.inl _ => P | Sum.inr _ => Q end) → R
  with Sum.inl _ => f | Sum.inr _ => g end.

Definition dec_carrier_decision {A : Type} (h : ∏ x y : A, x = y) (d : decidable A) :
  A = match d with Sum.inl _ => 1 | Sum.inr _ => 0 end.
Proof.
  elim d using Sum.Sum_rect > [ intro a | intro n ]. exact (ua (equiv_inhabited_prop_one h a)). exact (ua (equiv_empty n)).
Defined.
