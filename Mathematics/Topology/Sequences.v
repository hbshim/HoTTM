(** * Countable neighborhood bases and sequential tests *)
From HoTTM.Mathematics.Topology Require Export Nets.
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.
Local Open Scope subset_scope.

Section NaturalDirection.
  Definition sequence_direction : Direction ℕ.
  Proof.
    refine 'Direction.literal {| le := λ i j ↦ merely (nat_le i j);
      reflexive := λ i ↦ ptr (@Sig.pair _ _ Nat.zero (add_zero i));
      transitive := _; nonempty := ptr Nat.zero; directed := _ |}.
    - intros i j k e r. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [a u].
      refine '(PropTrunc_rec prop_trunc_is_prop _ r). intros [b v]. apply ptr.
      refine '(@Sig.pair _ _ (nat_add a b) _).
      exact ((add_assoc i a b)⁻¹ · ap (λ m ↦ nat_add m b) u · v)%_eq.
    - intros i j. apply ptr. refine '(@Sig.pair _ _ (nat_add i j) _).
      refine '(_, _).
      + apply ptr. exact (@Sig.pair _ _ j (refl _)).
      + apply ptr. exact (@Sig.pair _ _ i (add_comm j i)).
  Defined.

  Definition prefix_meet {X} (B : ℕ → Subset X) :=
    Nat.Nat_rect (λ _ ↦ Subset X) (B Nat.zero) (λ n U ↦ U ∩ B (Nat.succ n)).

  Definition prefix_below {X} (B : ℕ → Subset X) (i j : ℕ) (e : later sequence_direction i j) :
    prefix_meet B j ⊆ B i.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (prefix_meet B j ⊆ B i)) _ e). intros [k p].
    refine '(transport (λ m ↦ HProp.carrier (prefix_meet B m ⊆ B i)) p _). clear p.
    elim k using Nat.Nat_rect.
    - rewrite (add_zero i). elim i using Nat.Nat_rect.
      + exact (subset_refl _).
      + intros n _ x w. exact w.2.
    - intros n h. rewrite (add_succ i n). intros x w. exact (h x w.1).
  Defined.
End NaturalDirection.

Definition sequence_limit {X} (T : Topology X) (p : ℕ → X) (x : X) :=
  net_limit T sequence_direction p x.
Definition first_countable {X} (T : Topology X) :=
  ∏ x, exists_merely (λ B : ℕ → Subset X ↦ is_neighborhood_base T x B).
Definition sequential_closure {X} (T : Topology X) (A : Subset X) : Subset X :=
  λ x ↦ exists_merely (λ p : ℕ → X ↦ (∏ i, A (p i)) × sequence_limit T p x).

Definition sequential_below_closure {X} (T : Topology X) (A : Subset X) :
  sequential_closure T A ⊆ closure T A.
Proof.
  intros x w. refine '(PropTrunc_rec (HProp.witness (closure T A x)) _ w). intros [p [a h]].
  exact (cluster_in_closure (net_limit_cluster h) (A := A) a).
Defined.

(** Data needed to construct a sequence approaching a point of the
    closure. Only the shrinking traces at that point have to be sampled. *)
Definition samples_traces {X} (A : Subset X) :=
  ∏ B : ℕ → Subset X,
    (∏ i, inhabited (prefix_meet B i ∩ A)) →
    PropTrunc (∏ i, ∑ y, (prefix_meet B i ∩ A) y).

(** @math [7.3.30] Recover closure by sequences with a countable local base and samples. *)
Definition first_countable_closure {X} {T : Topology X} (base : first_countable T)
  (A : Subset X) (samples : samples_traces A) : closure T A ⊆ sequential_closure T A.
Proof.
  intros x c. refine '(PropTrunc_rec prop_trunc_is_prop _ (base x)). intros [B b].
  assert (n : ∏ i, neighborhood T x (prefix_meet B i)).
  { intro i. elim i using Nat.Nat_rect.
    - exact (local_base_member b Nat.zero).
    - intros j h. exact (neighborhood_meet T h (local_base_member b (Nat.succ j))). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (samples B
    (λ i ↦ (closure_meets T A x).1 c _ (n i)))). intro p.
  apply ptr. refine '(@Sig.pair _ _ (λ i ↦ (p i).1) _). refine '((λ i ↦ (p i).2.2), _).
  intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ ((b.2 U).1 u)). intros [i [a s]].
  apply ptr. refine '(@Sig.pair _ _ i _). intros j t. exact (s _ (prefix_below B i j t _ (p j).2.1)).
Defined.

Definition sequentially_open {X} (T : Topology X) (U : Subset X) :=
  ∏ p x, sequence_limit T p x → U x → eventually sequence_direction p U.

Section SequentialTests.
  Context {X : Type} {T : Topology X} (base : first_countable T)
    (samples : ∏ A : Subset X, samples_traces A).
  Definition sequence_closed (A : Subset X) : closed T A ↔ (sequential_closure T A ⊆ A).
  Proof.
    refine '(_, _).
    - intros v x a. exact (closure_of_closed v x (sequential_below_closure T A x a)).
    - intro h. apply ((closure_fixed T A).2). intros x a. exact (h x (first_countable_closure (T := T) base A (samples A) x a)).
  Defined.

  Definition sequence_open (U : Subset X) : is_open T U ↔ sequentially_open T U.
  Proof.
    refine '(_, _).
    - intros o p x l a. exact (l U (open_neighborhood T o a)).
    - intro h. apply (open_local T). intros x a. apply (dne (neighborhood T x U)). intro n.
      assert (c : closure T (complement U) x).
      { apply ((closure_negative T _ x).2). intro v.
        exact (n (neighborhood_upward (mem_eq (complement_involution U)) v)). }
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (first_countable_closure (T := T) base (complement U) (samples (complement U)) x c)).
      intros [p [b l]]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h p x l a)).
      intros [i t]. exact (b i (t i (Direction.reflexive sequence_direction i))).
  Defined.

  Definition sequence_continuity {Y} (S : Topology Y) (f : X → Y) :
    continuous T S f ↔ (∏ p x, sequence_limit T p x → sequence_limit S (f ∘ p) (f x)).
  Proof.
    refine '(_, _).
    - intros c p x l. exact ((net_continuity T S f x).1 ((continuity_at_points T S f).1 c x) _ _ _ l).
    - intros h U u. apply ((sequence_open (preimage f U)).2). intros p x l a.
      exact (h p x l U (open_neighborhood S u a)).
  Defined.
End SequentialTests.
