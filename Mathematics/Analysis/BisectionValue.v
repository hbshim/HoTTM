(** * The bisection value is the positive square root in the real field *)
From HoTTM.Mathematics.Analysis Require Export SquareRoot SquareRootTwo.
Import RationalScale CutAddition.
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
Module BisectionValue.
  Import SquareRootTwo.
  Definition bounds := Enclosures.squares bisection.
  Monomorphic Definition initial : lower 0%nat = I := refl _.
  Definition positive : O < lower 0%nat :=
    transport (λ t ↦ HProp.carrier (O < t)) initial⁻¹%_eq GroundProduct.positive_one.
  Monomorphic Definition two_positive : O < two :=
    RationalOrder.intro (Fractions.integral 2%Z) One.pt.
  Local Opaque RationalScale.line SquareRootTwo.bisection two.
  Definition identifies : dedekind = RealRoot.sqrt (incl two).
  Proof.
    apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [n h].
      destruct (decide_lt q O) as [k|k]. exact (ptr (Sum.inl k)).
      pose (a := midpoint q (lower n)). pose (i := midpoint_left _ _ h). pose (j := midpoint_right _ _ h).
      pose (p := mixed k i).
      exact (RealRoot.intro (incl two) i p (mixed_right (SquareDensity.monotone p j) (bounds n).1)).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [k|[a [[h p] v]]].
      + apply ptr. exists 0%nat. exact (trans k positive).
      + pose (e := between q a h). pose (n := index e).
        pose (s := SquareDensity.reflect_square (mixed_right positive (coherent 0%nat n))
          (mixed_right v (bounds n).2)).
        apply ptr. exists n. apply (shift_reflect e).
        exact (transport (λ z ↦ HProp.carrier (z < shift (lower n) e)) (close q a h)⁻¹%_eq
          (trans s (thin e))).
  Qed.
  Definition positive_root : PositiveProduct.positive dedekind.
  Proof. apply ptr. exists 0%nat. exact positive. Defined.
  (** @math [6.4.50] The real determined by the nested bisection intervals squares to $2$. *)
  Definition square : RealRing.mul dedekind dedekind = incl two :=
    (ap (λ t ↦ RealRing.mul t t) identifies · RealRoot.square _ (PositiveProduct.weak (incl two) two_positive))%_eq.
End BisectionValue.
