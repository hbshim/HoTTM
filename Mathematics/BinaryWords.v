From HoTTM.Mathematics Require Export FiniteTypes.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Fixed-width binary words enumerate the natural numbers below 2ⁿ.
    The leading bit selects one of two consecutive blocks. *)
Fixpoint binary_capacity (n : ℕ) : ℕ :=
  match n with Nat.zero => 1 | Nat.succ k => binary_capacity k + binary_capacity k end.

Definition two_blocks (A : Type) : (Two × A) ≃ Sum A A.
Proof.
  apply (equivalence_from_inverses
    (λ s : Two × A ↦ match s.1 with Two.zero => Sum.inl s.2 | Two.one => Sum.inr s.2 end)
    (Sum.Sum_rect _ _ (λ _ ↦ Two × A) (λ a ↦ (Two.zero,a)) (λ a ↦ (Two.one,a)))).
  - intros [[|] a]; exact (refl _).
  - intros [a|a]; exact (refl _).
Defined.

Definition binary_word_indices : ∏ n, finite_tuple Two n ≃ Fin (binary_capacity n).
Proof.
  induction n as [|n ih].
  - apply (equivalence_from_inverses (λ _ : One ↦ @Nat.first 0) (λ _ ↦ One.pt)).
    + intros [ ]. exact (refl _).
    + refine '(NaturalArithmetic.fin_cases (λ i ↦ Nat.first=i) (refl _) _).
      intro i. exact (disprove (Nat.fin_empty i)).
  - refine '(equiv_compose (two_blocks _) _).
    refine '(equiv_compose _ (fin_sum (binary_capacity n) (binary_capacity n))).
    apply (equivalence_from_inverses
      (Sum.Sum_rect _ _ (λ _ ↦ _) (λ a ↦ Sum.inl (ih a)) (λ a ↦ Sum.inr (ih a)))
      (Sum.Sum_rect _ _ (λ _ ↦ _) (λ i ↦ Sum.inl (Equiv.inverse ih i)) (λ i ↦ Sum.inr (Equiv.inverse ih i)))).
    + intros [a|a] > [exact (ap Sum.inl (Equiv.unit ih a)) | exact (ap Sum.inr (Equiv.unit ih a))].
    + intros [i|i] > [exact (ap Sum.inl (Equiv.counit ih i)) | exact (ap Sum.inr (Equiv.counit ih i))].
Defined.

(** Move the first entry of a nonempty tuple to the end. *)
Definition rotate_tuple (A : Type) : ∏ n, finite_tuple A (Nat.succ n) ≃ finite_tuple A (Nat.succ n).
Proof.
  induction n as [|n ih].
  - exact (id_equiv _).
  - pose (swap := λ t : A × (A × finite_tuple A n) ↦
      ((t.2.1,(t.1,t.2.2)) : A × (A × finite_tuple A n))).
    assert (twice : ∏ t, swap (swap t) = t).
    { intros [x [y xs]]. exact (refl _). }
    exact (equiv_compose (equivalence_from_inverses swap swap (λ t ↦ (twice t)⁻¹%_eq) twice)
      (sigma_fiber_equiv (λ _ : A ↦ ih))).
Defined.

Definition reverse_tuple (A : Type) : ∏ n, finite_tuple A n ≃ finite_tuple A n.
Proof.
  induction n as [|n ih].
  - exact (id_equiv _).
  - exact (equiv_compose (sigma_fiber_equiv (λ _ : A ↦ ih)) (rotate_tuple A n)).
Defined.

(** The first bit now has weight one. At width eight this is the bit order
    of the eight-bit product in Rocq's [Byte.of_bits] and [Byte.to_bits]. *)
Definition little_endian_word_indices n : finite_tuple Two n ≃ Fin (binary_capacity n) :=
  equiv_compose (reverse_tuple Two n) (binary_word_indices n).

Definition bounded_word_equiv n : finite_tuple Two n ≃ (∑ k : ℕ, nat_lt k (binary_capacity n)) :=
  equiv_compose (binary_word_indices n) (bounded_naturals (binary_capacity n)).
