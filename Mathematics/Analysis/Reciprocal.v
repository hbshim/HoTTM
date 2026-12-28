(** * Reciprocal of a positive cut *)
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

Module Reciprocal.
  Import GroundProduct.
  Local Notation pos := PositiveProduct.positive.
  Definition lower (x : D) (q : Q) := exists_merely (λ b ↦ U x b × (b * q < I)).
  Definition intro (x : D) {b q : Q} (p : U x b) (h : b * q < I) : lower x q.
  Proof. apply ptr. exists b. exact (p,h). Defined.
  Definition positive (x : D) : lower x O.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_inhabited x)). intros [b p].
    refine '(intro x p _). unfold Ground.zero. rewrite (times_zero R b). exact positive_one.
  Defined.
  Definition reciprocal (x : D) (t : pos x) : D.
  Proof.
    refine '(cut (lower x) _ _ _ _).
    - apply ptr. exists O. exact (positive x).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (round x O t)). intros [p [k h]].
      apply ptr. exists (divide I k). intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w).
      intros [b [u v]]. pose (r := right (quotient_positive k positive_one) (Dedekind.separated x p b h u)).
      rewrite (cancel I k) in r. exact (reflexive I (trans r v)).
    - intros p q s w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [b [u v]].
      exact (intro x u (trans (mul (Dedekind.separated x _ _ t u) s) v)).
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [b [u v]].
      pose (s := Dedekind.separated x _ _ t u).
      apply ptr. exists (divide (midpoint (b * p) I) s). refine '(_, _).
      + apply (reflect s). rewrite (cancel (midpoint (b * p) I) s). exact (midpoint_left _ _ v).
      + refine '(intro x u _). rewrite (cancel (midpoint (b * p) I) s). exact (midpoint_right _ _ v).
  Defined.
  Definition diff (x s : Q) : x * (-s + I) = -(x * s) + x :=
    (CommutativeRing.distrib R x _ _ · ap (λ z ↦ z + x * I) (RingIdentities.mul_neg R x s)
      · ap (CommutativeRing.add R (-(x * s))) (CommutativeRing.mul_one R x))%_eq.
  Definition squeeze (a b p s : Q) (j : p < b) (k : s < I)
    (u : b < a + (-(p * s) + p)) : b * s < a.
  Proof.
    assert (h : p * (-s + I) < b * (-s + I)). { exact (right ((Order.lt_zero cone _).2 k) j). }
    rewrite (diff p s) in h. rewrite (diff b s) in h.
    assert (v : b * s + b < a + b).
    { exact (transport (λ z ↦ HProp.carrier (b * s + b < z))
        (Ground.assoc a _ _ · ap (CommutativeRing.add R a)
          (Ground.swap _ (b * s) · Ground.undo _ _)%_eq)%_eq
        (transport (λ z ↦ HProp.carrier (z < (a + (-(b * s) + b)) + b * s))
          (Ground.swap b (b * s)) (Ground.right (b * s) (trans u (Ground.plus a h))))). }
    destruct (decide_lt (b * s) a) as [w|w]. exact w.
    exact (disprove (Ground.right_le b w v)).
  Qed.
  Definition product (x : D) (t : pos x) : PositiveProduct.mul x (reciprocal x t) = one.
  Proof.
    apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (q < I)) _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]]. exact (trans k positive_one).
      refine '(PropTrunc_rec (HProp.witness (q < I)) _ r). intros [c [m n]].
      exact (mixed h (trans (right v (Dedekind.separated x _ _ p m)) n)).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ (PositiveProduct.above one positive_one w)).
      intros [s [[h i] j]]. change (HProp.carrier (s < I)) in j.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (round x O t)). intros [p [k l]].
      assert (g : p * s < p).
      { exact (transport (λ z ↦ HProp.carrier (p * s < z)) (CommutativeRing.mul_one R p) (mul k j)). }
      refine '(PropTrunc_rec prop_trunc_is_prop _ (LocatorSearch.classical_brackets x)). intro f.
      pose (d := f (between _ _ g)).
      pose (a := RealComparison.Interval.lower d). pose (b := RealComparison.Interval.upper d).
      pose (m := RealComparison.Interval.left d). pose (n := RealComparison.Interval.right d).
      pose (r := Dedekind.separated x p b l n).
      assert (v : b * s < a).
      { apply (squeeze a b p s r j).
        exact (transport (λ z ↦ HProp.carrier (b < z)) (gap_shift _ _ g a) (RealComparison.Interval.thin d)). }
      pose (y := trans (GroundProduct.positive (trans k r) i) v).
      refine '(PositiveProduct.include x (reciprocal x t) y m (quotient_positive y i) _ _).
      + refine '(intro x n _). apply (reflect y).
        refine '(transport (λ z ↦ HProp.carrier (z < a * I)) (RingIdentities.swap R a b (divide s y) · ap (CommutativeRing.mul R b) (cancel s y))⁻¹%_eq _).
        exact (transport (λ z ↦ HProp.carrier (b * s < z)) (CommutativeRing.mul_one R a)⁻¹%_eq v).
      + rewrite (cancel s y). exact h.
  Qed.
End Reciprocal.
