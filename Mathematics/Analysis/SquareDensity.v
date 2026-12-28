(** * Positive rational squares meet every positive rational interval *)
From HoTTM.Mathematics.Analysis Require Export CutProduct.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation R := RationalScale.ring.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation U := Dedekind.upper.
Local Notation O := Ground.zero.
Local Notation I := Ground.one.
Local Notation down := Dedekind.Real.down.
Local Notation round := Dedekind.Real.round.
Local Notation incl := Dedekind.rational.
Module SquareDensity.
  Import GroundProduct.
  Definition increase (x : Q) {a : Q} (p : O < a) : x < x + a :=
    transport (λ z ↦ HProp.carrier (z < x + a)) (Ground.add_zero x) (Ground.plus x p).
  Definition increase_left (x : Q) {a : Q} (p : O < a) : x < a + x :=
    transport (λ z ↦ HProp.carrier (x < z)) (Ground.swap x a) (increase x p).
  Definition monotone {a b : Q} (p : O < a) (h : a < b) : a * a < b * b :=
    trans (mul p h) (right (trans p h) h).
  Definition weak {a b : Q} (p : O < a) (h : a ≤ b) : a * a ≤ b * b :=
    Ground.chain (mul_le p h) (right_le (mixed_right p h) h).
  Definition reflect_square {a b : Q} (p : O < b) (h : a * a < b * b) : a < b.
  Proof. destruct (decide_lt a b) as [t|t]. exact t. exact (disprove (weak p t h)). Defined.
  Definition large {r : Q} (p : O < r) : r < (r + I) * (r + I).
  Proof.
    refine '(trans (increase r positive_one) _).
    exact (transport (λ z ↦ HProp.carrier (z < (r + I) * (r + I)))
      (CommutativeRing.mul_one R (r + I)) (mul (plus p positive_one) (increase_left I p))).
  Defined.
  Definition expansion (x d : Q) : (x + d) * (x + d) = x * x + (x + x + d) * d.
  Proof.
    rewrite (RingIdentities.distrib_right R (x + x) d d).
    rewrite (RingIdentities.distrib_right R x x d).
    rewrite (CommutativeRing.distrib R (x + d) x d).
    rewrite (RingIdentities.distrib_right R x d x).
    rewrite (RingIdentities.distrib_right R x d d).
    rewrite (comm d x). rewrite (Ground.assoc (x * x) _ _).
    exact (ap (CommutativeRing.add R (x * x)) (Ground.assoc (x * d) (x * d) (d * d))⁻¹%_eq).
  Qed.
  Definition grid (d : Q) := iterate_from (λ x ↦ x + d) O.
  Definition grid_nonnegative (d : Q) (p : O < d) (n : ℕ) : O ≤ grid d n.
  Proof.
    elim n. exact (reflexive O). intros k h. exact (Ground.weak (mixed h (increase _ p))).
  Defined.
  Definition beyond (d : Q) (p : O < d) (b : Q) : exists_merely (λ n ↦ b < grid d n).
  Proof.
    pose (e := between O d p).
    assert (g : ∏ n, LocatorSearch.grid O e n = grid d n).
    { intro n. elim n. exact (refl _). intros k h.
      exact (gap_shift O d p _ · ap (λ z ↦ z + @Order.difference R d O) h ·
        ap (CommutativeRing.add R (grid d k))
          ((Ground.zero_add _)⁻¹ · Ground.undo O d)%_eq)%_eq. }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (LocatorSearch.beyond O b e)).
    intros [n h]. apply ptr. exists n. exact (transport (λ z ↦ HProp.carrier (b < z)) (g n) h).
  Defined.
  Definition dense (q r : Q) (u : O < q) (v : q < r) :
    exists_merely (λ a ↦ (O < a) × (q < a * a) × (a * a < r)).
  Proof.
    pose (p := trans u v). pose (b := r + I). pose (s := plus p positive_one).
    pose (m := b + b + I). pose (t := plus (plus s s) positive_one).
    pose (g := -q + r). pose (w := (Order.lt_zero cone _).2 v).
    pose (d := divide g t). pose (k := quotient_positive t w).
    assert (l : d < I).
    { apply (reflect t). refine '(transport (λ z ↦ HProp.carrier (m * d < z))
        (CommutativeRing.mul_one R m)⁻¹%_eq _).
      refine '(transport (λ z ↦ HProp.carrier (z < m)) (cancel g t)⁻¹%_eq _).
      refine '(trans _ (trans (increase r positive_one) (trans (increase b s) (increase _ positive_one)))).
      exact (transport (λ z ↦ HProp.carrier (g < z)) (Ground.undo q r) (increase_left g u)). }
    pose (f := grid d). pose (P := λ n ↦ q < f n * f n).
    assert (a : exists_merely (λ n ↦ P n)).
    { refine '(PropTrunc_rec prop_trunc_is_prop _ (beyond d k b)). intros [n h].
      apply ptr. exists n. exact (trans v (trans (large p) (monotone s h))). }
    destruct (least_index P (λ n ↦ decide_lt q (f n * f n)) a) as [[|n] [i j]].
    - exact (disprove (Ground.weak u (transport (λ z ↦ HProp.carrier (q < z)) (times_zero R O) i))).
    - pose (x := f n).
      assert (z : x * x ≤ q). { exact (j n (0%nat,ap Nat.succ (NaturalArithmetic.add_zero n))). }
      pose (h := reflect_square s (mixed z (trans v (large p)))).
      apply ptr. exists (x + d). refine '((mixed (grid_nonnegative d k n) (increase x k),i),_).
      rewrite (expansion x d).
      refine '(transport (λ z ↦ HProp.carrier (x * x + (x + x + d) * d < z))
        (ap (CommutativeRing.add R q) (cancel g t) · Ground.undo q r)%_eq _).
      exact (mixed (Ground.right_le _ z) (Ground.plus q (right k (Ground.sums (Ground.sums h h) l)))).
  Qed.
End SquareDensity.
