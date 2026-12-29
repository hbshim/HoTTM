(** * Sequential completeness with rational error bounds

    [within e x y] expresses x ≤ y + e through rational tests. A Cauchy
    sequence needs only a mere tail at each tolerance. A supplied tail
    bound works unchanged for convergence to the constructed limit. *)
From HoTTM.Mathematics.Analysis Require Export LocatorSearch.
Module RealLimits.
  Import RationalScale.
  Local Open Scope enclosure_scope.
  Local Notation D := Dedekind.Real.Real.
  Local Notation L := Dedekind.Real.lower.
  Local Notation C := Cauchy.Real.Real.
  Local Opaque RationalScale.line.
  Definition self (n : ℕ) : nat_le n n := (0%nat,NaturalArithmetic.add_zero n).
  Definition left (n m : ℕ) : nat_le n (n + m)%nat := (m,refl _).
  Definition right (n m : ℕ) : nat_le m (n + m)%nat := (n,NaturalArithmetic.add_comm m n).
  Definition within (e : E) (x y : D) := ∏ p, L x (shift p e) → L y p.
  Definition close_at (e : E) (x y : D) := within e x y × within e y x.
  (** @math [6.5.10] Pairwise $\varepsilon$-bound from $N$ onward. *)
  Definition tail (f : ℕ → D) (e : E) (n : ℕ) :=
    ∏ i j, nat_le n i → nat_le n j → within e (f i) (f j).
  (** @math [6.5.20] A tail exists for every $\varepsilon$, with no chosen rate. *)
  Definition cauchy (f : ℕ → D) := ∏ e, PropTrunc (∑ n, tail f e n).
  Definition converges (f : ℕ → D) (x : D) :=
    ∏ e, PropTrunc (∑ n, ∏ i, nat_le n i → close_at e (f i) x).

  Definition separate (p q : Q) (s : p < q) :
    let e := LocatorSearch.quarter (between p q s) in shift (shift p e) e < q :=
    transport (λ t ↦ HProp.carrier (shift (shift p (LocatorSearch.quarter (between p q s)))
      (LocatorSearch.quarter (between p q s)) < t)) (close p q s) (LocatorSearch.bound p _).

  Section Limit.
    Context (f : ℕ → D).
    Definition eventually (q : Q) := ∑ n, ∏ i, nat_le n i → L (f i) q.
    Definition lower : Subset Q := λ p ↦ exists_merely (λ q ↦ (p < q) × eventually q).
    Definition intro {p q : Q} (h : p < q) (w : eventually q) : lower p :=
      ptr (@Sig.pair _ (λ t ↦ (p < t) × eventually t) q (h,w)).
    Definition from_tail {n : ℕ} {e : E} (t : tail f e n) {i : ℕ} (s : nat_le n i)
      (p : Q) (h : L (f i) (shift p e)) : lower p.
    Proof.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.round (f i) _ h)).
      intros [r [u w]]. refine '(@intro p (retreat r e) _ _).
      - exact (shift_reflect e _ _ (transport (λ z ↦ HProp.carrier (shift p e < z))
          (restore r e)⁻¹%_eq u)).
      - exists n. intros j k. exact (t i j s k _ (transport (λ z ↦ HProp.carrier (L (f i) z))
          (restore r e)⁻¹%_eq w)).
    Defined.
    Definition to_tail {n : ℕ} {e : E} (t : tail f e n) {i : ℕ} (s : nat_le n i)
      (p : Q) (h : lower (shift p e)) : L (f i) p.
    Proof.
      refine '(PropTrunc_rec (HProp.witness (L (f i) p)) _ h).
      intros [q [u [m w]]]. apply (t (n+m)%nat i (left n m) s).
      exact (Dedekind.Real.down _ _ _ u (w _ (right n m))).
    Defined.
    Context (c : cauchy f).
    (** @math [6.5.30] Eventual lower bounds with room to spare form the cut. *)
    Definition limit : D.
    Proof.
      refine 'Dedekind.Real.literal {| lower := lower; has_lower := _; has_bound := _;
        down := _; round := _; locate := _ |}.
      - refine '(PropTrunc_rec prop_trunc_is_prop _ (c unit)). intros [n t].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_lower (f n))). intros [q h].
        apply ptr. exists (retreat q unit). exact (from_tail t (self n) _
          (transport (λ z ↦ HProp.carrier (L (f n) z)) (restore q unit)⁻¹%_eq h)).
      - refine '(PropTrunc_rec prop_trunc_is_prop _ (c unit)). intros [n t].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_bound (f n))). intros [q h].
        apply ptr. exists (shift q unit). intro w. exact (h (to_tail t (self n) q w)).
      - intros p q h w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [r [u v]].
        exact (intro (trans h u) v).
      - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [r [u v]].
        apply ptr. exists (midpoint p r). exact (midpoint_left p r u,intro (midpoint_right p r u) v).
      - intros p q h. pose (e := LocatorSearch.quarter (between p q h)).
        refine '(PropTrunc_rec prop_trunc_is_prop _ (c e)). intros [n t].
        assert (s : shift p e < retreat q e).
        { exact (shift_reflect e _ _ (transport (λ z ↦ HProp.carrier (shift (shift p e) e < z))
            (restore q e)⁻¹%_eq (separate p q h))). }
        refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.locate (f n) _ _ s)).
        intros [u|u].
        + exact (ptr (Sum.inl (from_tail t (self n) p u))).
        + refine '(PropTrunc_rec prop_trunc_is_prop _ u). intros [r [v w]].
          apply ptr. apply Sum.inr. apply (Dedekind.upper_intro (L := lower) (r := shift r e)).
          * exact (transport (λ z ↦ HProp.carrier (shift r e < z)) (restore q e) (shift_lt e _ _ v)).
          * intro k. exact (w (to_tail t (self n) r k)).
    Defined.
    (** @math [6.5.40] The same $N$ and $\varepsilon$ work against the limit. *)
    Definition error {e : E} {n : ℕ} (t : tail f e n) (i : ℕ) (s : nat_le n i) :
      close_at e (f i) limit := (from_tail t s,to_tail t s).
    (** @math [6.5.50] Every Cauchy sequence converges to its limit cut. *)
    Definition complete : converges f limit.
    Proof.
      intro e. refine '(PropTrunc_rec prop_trunc_is_prop _ (c e)). intros [n t].
      apply ptr. exists n. exact (error t).
    Defined.
  End Limit.

  Definition limits_le (f : ℕ → D) (x y : D) (h : converges f x) (k : converges f y) :
    Dedekind.le x y.
  Proof.
    intros p w. refine '(PropTrunc_rec (HProp.witness (L y p)) _ (Dedekind.Real.round x p w)).
    intros [q [s v]]. pose (e := LocatorSearch.quarter (between p q s)).
    refine '(PropTrunc_rec (HProp.witness (L y p)) _ (h e)). intros [n a].
    refine '(PropTrunc_rec (HProp.witness (L y p)) _ (k e)). intros [m b].
    apply (b _ (right n m)).1. apply (a _ (left n m)).2.
    exact (Dedekind.Real.down x _ _ (separate p q s) v).
  Defined.
  (** @math [6.5.60] Two limits of a real sequence coincide. *)
  Definition unique (f : ℕ → D) (x y : D) (h : converges f x) (k : converges f y) : x = y :=
    Dedekind.ext x y (limits_le f x y h k) (limits_le f y x k h).

  (** The inverse needs mere simultaneous brackets, not chosen names
      for the terms of the sequence. *)
  Definition comparison_sequence (f : ℕ → C) := λ n ↦ RealComparison.compare (f n).
  Definition cauchy_limit (f : ℕ → C) (c : cauchy (comparison_sequence f)) :=
    LocatorSearch.to_cauchy (limit _ c).
  Definition cauchy_complete (f : ℕ → C) (c : cauchy (comparison_sequence f)) :
    converges (comparison_sequence f) (RealComparison.compare (cauchy_limit f c)) := complete _ c.
End RealLimits.
