(** * Truncation levels and their order *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Trunc.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Foundation Require Truncation.
From HoTTM.Mathematics Require Export EquivalenceAlgebra.
From HoTTM.Infra Require Import Number Datatypes.
Export Truncation (truncated, truncated_equiv, paths_contr_of_prop, truncated_forall).

Fixpoint index_raise@{i j |} (k : trunc_index@{i}) (n : Nat.Nat@{j}) : trunc_index@{i} :=
  match n with Nat.zero => k | Nat.succ m => trunc_index_S (index_raise k m) end.

Fixpoint index_raise_tail@{i j |} (k : trunc_index@{i}) (n : Nat.Nat@{j}) : trunc_index@{i} :=
  match n with Nat.zero => k | Nat.succ m => index_raise_tail (trunc_index_S k) m end.

Definition index_raise_tail_succ n : ∏ k,
  index_raise_tail (trunc_index_S k) n = trunc_index_S (index_raise_tail k n).
Proof.
  induction n as [|n ih]. exact (λ k ↦ refl _). exact (λ k ↦ ih (trunc_index_S k)).
Defined.

Definition index_raise_agree k n : index_raise k n = index_raise_tail k n.
Proof.
  induction n as [|n ih]. exact (refl _).
  exact (ap trunc_index_S ih · (index_raise_tail_succ n k)⁻¹)%_eq.
Defined.

Definition nat_index@{i j |} (n : Nat.Nat@{j}) : trunc_index@{i} := trunc_index_S (trunc_index_S (index_raise minus_two n)).

Definition index_raise_zero@{i j +} (n : Nat.Nat@{j}) :
  index_raise_tail@{i j} (nat_index@{i j} Nat.zero) n = nat_index@{i j} n.
Proof.
  induction n as [|n ih]. exact (refl _).
  exact (index_raise_tail_succ n _ · ap trunc_index_S ih)%_eq.
Defined.

Definition index_decimal (d : int) : option (trunc_index@{Set}) :=
  match d with
  | dPos v => Some (nat_index (of_uint v))
  | dNeg v => match of_uint v with
              | Nat.zero => Some (nat_index Nat.zero)
              | Nat.succ Nat.zero => Some (trunc_index_S minus_two)
              | Nat.succ (Nat.succ Nat.zero) => Some minus_two
              | _ => None
              end
  end.

Definition index_numeral (d : num_int) : option (trunc_index@{Set}) :=
  match d with IntDecimal v => index_decimal v | IntHexadecimal _ => None end.

Fixpoint index_nat@{i j |} (n : trunc_index@{i}) : Nat.Nat@{j} :=
  match n with minus_two => Nat.zero@{j} | trunc_index_S k => Nat.succ@{j} (index_nat k) end.

Definition index_digits@{i +} (n : trunc_index@{i}) (acc : uint) : uint :=
  to_uint_little (match n with trunc_index_S (trunc_index_S k) => index_nat@{i Set} k | _ => Nat.zero@{Set} end) acc.

Definition index_int@{i +} (n : trunc_index@{i}) : int :=
  match n with
  | minus_two => dNeg (D2 DNil)
  | trunc_index_S minus_two => dNeg (D1 DNil)
  | trunc_index_S (trunc_index_S k) => dPos (to_uint (index_nat@{i Set} k))
  end.

Fixpoint index_add@{i |} (m n : trunc_index@{i}) : trunc_index@{i} :=
  match m with minus_two => n | trunc_index_S k => trunc_index_S (index_add k n) end.

Definition index_add_zero m : index_add m minus_two = m.
Proof.
  induction m as [|k ih]. exact (refl _). exact (ap trunc_index_S ih).
Defined.

Definition index_add_succ m n : index_add m (trunc_index_S n) = trunc_index_S (index_add m n).
Proof.
  induction m as [|k ih]. exact (refl _). exact (ap trunc_index_S ih).
Defined.

Definition index_add_comm m n : index_add m n = index_add n m.
Proof.
  induction n as [|k ih]. exact (index_add_zero m). exact (index_add_succ m k · ap trunc_index_S ih)%_eq.
Defined.

(** Its witnesses are the small unit and empty types, independently of the index universe. *)
Fixpoint index_le@{i |} (m n : trunc_index@{i}) : Set :=
  match m, n with
  | minus_two, _ => 1
  | trunc_index_S _, minus_two => 0
  | trunc_index_S i, trunc_index_S j => index_le i j
  end.

Fixpoint index_le_step@{i +} (n : trunc_index@{i}) : index_le n (trunc_index_S n) :=
  match n with minus_two => One.pt | trunc_index_S k => index_le_step k end.

Definition index_pred@{i |} (m : trunc_index@{i}) : trunc_index@{i} :=
  match m with minus_two => minus_two | trunc_index_S k => k end.

Definition index_succ_pred@{i +} (n : trunc_index@{i}) :
  index_le (trunc_index_S minus_two) n → trunc_index_S (index_pred n) = n.
Proof.
  revert n. intros [|k]. intros []. intros _. exact (refl _).
Defined.

Definition index_add_pred_ge_one@{i +} (a b : trunc_index@{i}) (h : index_le (trunc_index_S minus_two) b) :
  index_add a (index_pred b) = index_pred (index_add a b).
Proof.
  revert a. intros [|a]. exact (refl _).
  revert b h. intros [|b] h. exact (match h with end). exact ((index_add_succ a b)⁻¹%_eq).
Defined.

Definition index_le_zero n : index_le n minus_two → n = minus_two.
Proof.
  revert n. intros [|m]. intros _. exact (refl _). intros [].
Defined.

Definition index_le_trans a : ∏ b c, index_le a b → index_le b c → index_le a c.
Proof.
  induction a as [|a ih].
  - exact (λ b c p q ↦ One.pt).
  - intros [|b] [|c] p q.
    exact (match p with end).
    exact (match p with end).
    exact (match q with end).
    exact (ih b c p q).
Defined.

Fixpoint index_le_refl@{i +} (n : trunc_index@{i}) : index_le n n :=
  match n with minus_two => One.pt | trunc_index_S k => index_le_refl k end.

Definition index_le_add n m : index_le n (index_add m n).
Proof.
  induction m as [|m ih]. exact (index_le_refl n).
  exact (index_le_trans _ _ _ ih (index_le_step _)).
Defined.

Fixpoint index_min@{i |} (m n : trunc_index@{i}) : trunc_index@{i} :=
  match m, n with
  | trunc_index_S i, trunc_index_S j => trunc_index_S (index_min i j)
  | _, _ => minus_two
  end.

Definition index_min_zero m : index_min m minus_two = minus_two.
Proof.
  revert m. intros [|m]; exact (refl _).
Defined.

Definition index_min_comm m : ∏ n, index_min m n = index_min n m.
Proof.
  induction m as [|m ih]. exact (λ n ↦ (index_min_zero n)⁻¹%_eq).
  intros [|n]. exact (refl _). exact (ap trunc_index_S (ih n)).
Defined.

Definition index_min_choice m : ∏ n, (index_min m n = m) + (index_min m n = n).
Proof.
  induction m as [|m ih]. exact (λ n ↦ Sum.inl (refl _)).
  intros [|n]. exact (Sum.inr (refl _)).
  elim (ih n) using Sum.Sum_rect > [ intro p | intro p ]. exact (Sum.inl (ap trunc_index_S p)). exact (Sum.inr (ap trunc_index_S p)).
Defined.

Definition index_min_le_left m : ∏ n, index_le (index_min m n) m.
Proof.
  induction m as [|m ih]. exact (λ n ↦ One.pt). intros [|n]. exact (One.pt). exact (ih n).
Defined.

Definition index_min_le_right m n : index_le (index_min m n) n :=
  transport (λ k ↦ index_le k n) (index_min_comm n m) (index_min_le_left n m).

Fixpoint truncated_induction (P : ∏ (A : Type) (n : trunc_index@{Set}), truncated n A → Type)
  (base : ∏ (A : Type) (a : A) (c : ∏ x, a = x), P A minus_two (a, c))
  (step : ∏ (A : Type) (n : trunc_index@{Set}) (h : ∏ x y : A, truncated n (x = y)),
    (∏ x y, P (x = y) n (h x y)) → P A (trunc_index_S n) h)
  (n : trunc_index@{Set}) : ∏ (A : Type) (h : truncated n A), P A n h.
Proof.
  revert n. intros [|n]. intros A [a c]. exact (base A a c).
  intros A h. exact (step A n h (λ x y ↦ truncated_induction P base step n (x = y) (h x y))).
Defined.

Definition trunc_codomain (n : trunc_index@{Set}) (A : Type) : truncated n A → A → Type :=
  match n return truncated n A → A → Type with
  | minus_two => λ h y ↦ h.1 = y
  | trunc_index_S k => λ _ y ↦ ∏ x, truncated k (y = x)
  end.

Definition trunc_projection n A (h : truncated n A) : ∏ x, trunc_codomain n A h x.
Proof.
  revert n h. intros [|k] h. exact h.2. exact h.
Defined.

Definition trunc_succ (n : trunc_index@{Set}) (A : Type) :
  truncated n A → truncated (trunc_index_S n) A.
Proof.
  revert A. induction n as [|k ih].
  - intros A c x y. exact (paths_contr c x y).
  - intros A t x y. exact (ih (x = y) (t x y)).
Defined.

Definition truncated_le n : ∏ m, index_le m n → ∏ A : Type, truncated m A → truncated n A.
Proof.
  induction n as [|n ih].
  - intros [|m] p. exact (λ A t ↦ t). exact (match p with end).
  - intros [|m] p A h.
    + exact (trunc_succ n A (ih minus_two One.pt A h)).
    + exact (λ x y ↦ ih m p (x = y) (h x y)).
Defined.

Definition truncated_map (n : trunc_index@{Set}) {A B : Type} (f : A → B) :=
  ∏ y, truncated n (Fiber.Fiber f y).

Definition prop_of_paths_contr {A : Type} (h : truncated (trunc_index_S minus_two) A) :
  ∏ x y : A, x = y := λ x y ↦ (h x y).1.

Definition truncated_witness_unique (n : trunc_index@{Set}) (A : Type) :
  ∏ s t : truncated n A, s = t.
Proof.
  revert A. induction n as [|k ih].
  - intros A s t. exact ((Logic.isprop (Logic.contr_pred_is_hprop _)) s t).
  - intros A s t. apply (eqv (funext_equiv _ _)). intro x. apply (eqv (funext_equiv _ _)). intro y.
    exact (ih (x = y) (s x y) (t x y)).
Defined.

Definition truncated_inhabited (n : trunc_index@{Set}) (A : Type) :
  (A → truncated (trunc_index_S n) A) → truncated (trunc_index_S n) A :=
  λ t x y ↦ t x x y.
