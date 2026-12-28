From HoTTM.Mathematics Require Export Arithmetic.NaturalArithmetic Decisions.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

Definition nat_le_prop (a b : ℕ) : is_prop (nat_le a b) :=
  λ u v ↦ subtype_eq (λ _ ↦ nat_is_set _ _) (cancel_add a _ _ (u.2 · v.2⁻¹)%_eq).

(** A first successful test records all preceding failures. *)

Definition first_witness (P : ℕ → Type) (n : ℕ) := P n × (∏ k, nat_lt k n → P k → Zero).
Definition first_below (P : ℕ → Type) (d : ∏ i, decidable (P i)) :
  ∏ n, Sum (∑ i, nat_lt i n × first_witness P i) ((∑ i, nat_lt i n × P i) → Zero).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ Sum (∑ i, nat_lt i n × first_witness P i) ((∑ i, nat_lt i n × P i) → Zero)) _ _).
  - apply Sum.inr. intros [i [h _]]. exact (succ_ne_zero h.2).
  - intros n [w|none].
    + apply Sum.inl. exists w.1. exact ((Nat.succ w.2.1.1,(add_succ _ _ · ap Nat.succ w.2.1.2)%_eq),w.2.2).
    + elim (d n) using Sum.Sum_rect.
      * intro p. apply Sum.inl. exists n. exact ((0,add_zero _),(p,λ k h t ↦ none (k,(h,t)))).
      * intro hn. apply Sum.inr. intros [i [h p]].
        elim (le_cases (a:=i) (b:=n) (h.1,ap nat_pred h.2)) using Sum.Sum_rect.
        -- intro e. exact (hn (transport P e p)).
        -- intro k. exact (none (i,(k,p))).
Defined.

Definition le_transitive {a b c : ℕ} (h : nat_le a b) (k : nat_le b c) : nat_le a c :=
  (h.1+k.1,((add_assoc a h.1 k.1)⁻¹ · ap (λ t ↦ t+k.1) h.2 · k.2)%_eq).
Definition first_unique (P : ℕ → HProp) : is_prop (∑ n, first_witness (λ k ↦ HProp.carrier (P k)) n).
Proof.
  intros [a [p ha]] [b [q hb]].
  apply (subtype_eq (λ n ↦ HProp.witness (and (P n) HProp.literal {| carrier := _;
    witness := forall_prop (λ i ↦ forall_prop (λ _ ↦ HProp.witness (negation_prop (P i)))) |}))).
  elim (compare_gap a b) using Sum.Sum_rect.
  - intro h. elim (le_cases h) using Sum.Sum_rect. exact (id _).
    intro lt. exact (disprove (hb a lt p)).
  - intro lt. exact (disprove (ha b lt q)).
Defined.
