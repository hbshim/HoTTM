(** * Rational density and the completion property of regular names *)
From HoTTM.Mathematics.Analysis Require Export Cauchy.
Import RationalScale.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Module RegularCompletion.
  Import Cauchy.
  Local Notation A := Approximation.
  Local Notation C := Real.
  Local Notation lo := Approximation.lower.
  Local Notation hi := Approximation.upper.
  Local Notation L := Real.lower.
  Definition represents (a : A) (x : C) :=
    ∏ e, Cauchy.le (rational (lo a e)) x × Cauchy.le x (rational (hi a e)).
  Definition encloses (a : A) : represents a (limit a) := λ e ↦ (lower_bound a e,upper_bound a e).
  Definition names (x : C) : exists_merely (λ a ↦ limit a = x).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.witness x)). intros [a h].
    apply ptr. exists a. exact (ext (limit a) x h).
  Defined.
  Definition dense (x : C) (e : E) :
    exists_merely (λ q ↦ Cauchy.le (rational q) x × Cauchy.le x (rational (shift q e))).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (names x)). intros [a k]. rewrite <- k.
    apply ptr. exists (lo a e). refine '(lower_bound a e,_).
    intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ (upper_bound a e p w)).
    intros [j h]. exact (lower_intro (constant _) unit _ (trans h (Approximation.thin a e))).
  Defined.
  Definition rounded (x : C) (p : Q) (w : L x p) : exists_merely (λ q ↦ (p < q) × L x q).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (names x)). intros [a k].
    revert w. rewrite <- k. intro v. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [e h].
    apply ptr. exists (midpoint p (lo a e)).
    exact (midpoint_left _ _ h,lower_intro a e _ (midpoint_right _ _ h)).
  Defined.
  Definition unique (a : A) (x : C) (h : represents a x) : limit a = x.
  Proof.
    apply ext. apply subset_ext.
    - intros p w. refine '(PropTrunc_rec (HProp.witness (L x p)) _ w). intros [e s].
      exact ((h e).1 p (lower_intro (constant _) unit _ s)).
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ (rounded x p w)). intros [q [s v]].
      pose (e := between p q s).
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((h e).2 q v)). intros [j t].
      apply (lower_intro a e). apply (shift_reflect e).
      exact (transport (λ z ↦ HProp.carrier (z < shift (lo a e) e)) (close p q s)⁻¹%_eq
        (trans t (Approximation.thin a e))).
  Defined.
End RegularCompletion.
