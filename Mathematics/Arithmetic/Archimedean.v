(** * Unbounded rational grids and least successful tests *)
From HoTTM.Mathematics.Arithmetic Require Export RationalIntervals LeastWitness.

Definition iterate_from {X : Type} (f : X → X) (x : X) : ℕ → X :=
  Nat.Nat_rect (λ _ ↦ X) x (λ _ ↦ f).

(** The least witness is unique, so a mere bound suffices for an actual
    search. On a supplied bound the search runs by finite recursion. *)
Definition least_index (P : ℕ → HProp) (d : ∏ n, decidable (P n))
  (w : exists_merely (λ n ↦ P n)) :
  ∑ i, first_witness (λ k ↦ HProp.carrier (P k)) i.
Proof.
  refine '(PropTrunc_rec (first_unique P) _ w). intros [n p].
  destruct (first_below (λ k ↦ HProp.carrier (P k)) d (Nat.succ n)) as [[i [h t]]|bad].
  - exact (i,t).
  - exact (disprove (bad (n,((0%nat,ap Nat.succ (add_zero n)),p)))).
Defined.

Module Archimedean.
  Local Open Scope integer_scope.
  Local Notation pos := IntegerOrder.positive.
  Definition index (x : ℤ) := Nat.succ (Integer.magnitude x).
  Definition successor (n : ℕ) : Integer.of_nat (Nat.succ n) = 1 + Integer.of_nat n.
  Proof. destruct n. all: exact (refl _). Defined.
  Definition exceeds (x : ℤ) : pos (-x + Integer.of_nat (index x)).
  Proof.
    destruct x as [|[k|k]].
    - exact One.pt.
    - pose (z := Integer.of_nat (Nat.succ k)).
      change (HProp.carrier (pos (-z + (1 + z)))).
      rewrite (SignedLaws.add_comm 1 z).
      rewrite (undo_left (additive_group SignedRing.ring) z 1 : -z + (z + 1) = 1).
      exact One.pt.
    - exact One.pt.
  Defined.
  Definition scaled (x d : ℤ) (h : pos d) : pos ((-x) * 1 + Integer.of_nat (index x) * d).
  Proof.
    rewrite (SignedLaws.one _). destruct d as [|[k|k]].
    - exact (disprove h).
    - pose (z := Integer.of_nat (index x)).
      change (HProp.carrier (pos (-x + z * Integer.of_nat (Nat.succ k)))).
      rewrite (successor k). rewrite (SignedLaws.distrib z _ _). rewrite (SignedLaws.one z).
      rewrite <- (SignedLaws.add_assoc _ _ _).
      destruct k.
      + change (HProp.carrier (pos ((-x + z) + z * 0))). rewrite (Integer.mul_zero z). rewrite (Integer.add_zero _). exact (exceeds x).
      + exact (IntegerOrder.sum _ _ (exceeds x) (IntegerOrder.product z (Integer.of_nat (Nat.succ k)) One.pt One.pt)).
    - exact (disprove h).
  Defined.
  Local Open Scope rational_scope.
  Import Rational RationalInterval.
  Definition natural (n : ℕ) := of_integer (Integer.of_nat n).
  Definition upper (x : ℚ) := exists_merely (λ n ↦ x < natural n).
  Definition unbounded : ∏ x, upper x.
  Proof.
    refine '(quotient_ind_prop upper _). intro a.
    pose (n := index (Fraction.numerator a)).
    exact (ptr (@Sig.pair _ (λ k ↦ HProp.carrier (value a < natural k)) n
      (RationalOrder.intro (Fractions.add (Fractions.neg a) (Fractions.integral (Integer.of_nat n)))
        (scaled _ _ (Fraction.positive a))))).
  Defined.
  Local Opaque Rational.add Rational.neg Rational.mul.
  Definition next (n : ℕ) : natural (Nat.succ n) = one + natural n :=
    (ap of_integer (successor n) · RingHom.preserves_add embedding _ _)%_eq.
  Definition grid (a e : ℚ) := iterate_from (λ t ↦ t + e) a.
  Definition grid_formula (a e : ℚ) (n : ℕ) : grid a e n = a + e * natural n.
  Proof.
    elim n.
    - exact ((add_zero a)⁻¹ · ap (add a) (times_zero ring e)⁻¹%_eq)%_eq.
    - intros k ih. change (grid a e k + e = a + e * natural (Nat.succ k)).
      rewrite (next k). rewrite (distrib _ _ _). rewrite (mul_one e).
      rewrite (add_comm e (e * natural k)). rewrite <- (add_assoc _ _ _).
      exact (ap (λ t ↦ t + e) ih).
  Defined.
  Definition beyond (a b e : ℚ) (s : RationalOrder.positive e) :
    exists_merely (λ n ↦ b < grid a e n).
  Proof.
    pose (u := invert e (RationalOrder.nonzero e s)).
    pose (t := u.1 * gap a b).
    assert (h : a + e * t = b).
    { exact (ap (add a) ((mul_assoc e u.1 _)⁻¹ · ap (λ z ↦ mul z (gap a b)) u.2⁻¹%_eq ·
        left_one ring (gap a b))%_eq · close a b)%_eq. }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (unbounded t)). intros [n p].
    apply ptr. exists n. rewrite (grid_formula a e n).
    exact (transport (λ z ↦ HProp.carrier (z < a + e * natural n)) h
      (translate a (Order.multiply RationalOrder.cone e _ _ s p))).
  Defined.
End Archimedean.
