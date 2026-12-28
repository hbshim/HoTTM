(** * A modulus for the nested bisections

    While ε ≤ 2⁻ⁿ, each earlier decrease pays for one grid step ε.
    Thus nε + 2⁻ⁿ ≤ 1. A grid point past 1 bounds the search. *)
From HoTTM.Mathematics Require Export Analysis.Precision Arithmetic.Bisection.
Module DyadicPrecision.
  Import Rational RationalInterval SqrtTwo.
  Local Open Scope rational_scope.
  Local Opaque Rational.add Rational.neg Rational.mul SqrtTwo.state.
  Definition error_positive (n : ℕ) : RationalOrder.positive (error n).
  Proof.
    elim n. exact (PositiveCone.contains_one RationalOrder.cone).
    intros k h. exact (half_positive (error k) h).
  Defined.
  Definition decrease (n : ℕ) : error (Nat.succ n) < error n :=
    transport (λ q ↦ HProp.carrier (error (Nat.succ n) < q)) (twice (error n))
      (extend _ _ (error_positive (Nat.succ n))).
  Definition move (a : ℚ) {x y : ℚ} (p : x ≤ y) : a + x ≤ a + y.
  Proof.
    rewrite (add_comm a x). rewrite (add_comm a y). exact (Precision.shift_weak a _ _ p).
  Defined.
  Definition spent (e : ℚ) := Archimedean.grid zero e.
  Definition budget (e : ℚ) (n : ℕ) (p : e ≤ error n) : spent e n + error n ≤ one.
  Proof.
    revert p. elim n.
    - intro h. exact (transport (λ q ↦ HProp.carrier (q ≤ one)) (left_zero ring one)⁻¹%_eq
        (reflexive one)).
    - intros k ih h. pose (d := error (Nat.succ k)).
      change (HProp.carrier (spent e k + e + d ≤ one)).
      refine '(le_trans (Precision.shift_weak d _ _ (move (spent e k) h)) _).
      exact (transport (λ q ↦ HProp.carrier (q ≤ one))
        (add_assoc (spent e k) d d · ap (add (spent e k)) (twice (error k)))⁻¹%_eq
        (ih (le_trans h (weak (decrease k))))).
  Defined.
  Definition small (e : Precision.Precision) : exists_merely (λ n ↦ error n < e.1).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Archimedean.beyond zero one e.1 e.2)).
    intros [n h]. apply ptr. exists n. destruct (decide_lt (error n) e.1) as [p|p].
    - exact p.
    - exact (disprove (budget e.1 n p (trans h (extend _ _ (error_positive n))))).
  Defined.
  Definition first (e : Precision.Precision) :=
    least_index (λ n ↦ error n < e.1) (λ n ↦ decide_lt (error n) e.1) (small e).
  Definition index (e : Precision.Precision) := (first e).1.
  Definition thin (e : Precision.Precision) : upper (index e) < lower (index e) + e.1.
  Proof.
    pose (k := index e).
    exact (transport (λ t ↦ HProp.carrier (t < lower k + e.1))
      (ap (add (lower k)) (width_error k)⁻¹%_eq · Dyadic.advance (state k))%_eq
      (translate (lower k) (first e).2.1)).
  Defined.

  Definition included (i j : ℕ) (p : nat_le i j) :
    (lower i ≤ lower j) × (upper j ≤ upper i).
  Proof.
    destruct p as [d h]. revert j h. elim d.
    - intros j h. rewrite <- h. rewrite (NaturalArithmetic.add_zero i).
      exact (reflexive _,reflexive _).
    - intros k ih j h. rewrite <- h. rewrite (add_succ i k).
      pose (t := ih (i + k)%nat (refl _)).
      exact (le_trans t.1 (nested _).1,le_trans (nested _).2 t.2).
  Defined.
  Definition coherent (i j : ℕ) : lower i ≤ upper j.
  Proof.
    destruct (compare_gap i j) as [p|p].
    - exact (le_trans (included i j p).1 (weak (ordered (state j)))).
    - exact (le_trans (weak (ordered (state i))) (included j i
        (Nat.succ p.1,(add_succ j p.1 · p.2)%_eq)).2).
  Defined.
End DyadicPrecision.
