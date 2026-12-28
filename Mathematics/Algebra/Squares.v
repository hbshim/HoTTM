(** * Sums of squares over an ordered ring *)
From HoTTM.Mathematics.Algebra Require Export RingIdentities.
Module Squares.
  Import RingIdentities.
  Section Laws.
    Context {R : CommutativeRing} (P : PositiveCone R) (L : LinearOrderStructure P).
    Local Notation pos := (PositiveCone.positive P).
    Local Notation zero := (CommutativeRing.zero R).
    Local Notation opp := (CommutativeRing.neg R).
    Local Notation plus := (CommutativeRing.add R).
    Local Notation times := (CommutativeRing.mul R).
    Definition nonnegative (x : R) := pos (opp x) → Zero.
    Definition square_zero (x : R) (h : pos (times x x) → Zero) : x = zero.
    Proof.
      apply (LinearOrderStructure.tight L).
      - intro p. exact (h (PositiveCone.product P _ _ p p)).
      - intro p. apply h.
        assert (e : times (opp x) (opp x) = times x x). { ring_identity R. }
        exact (transport (λ t ↦ HProp.carrier (pos t)) e (PositiveCone.product P _ _ p p)).
    Defined.
    Definition square (x : R) : nonnegative (times x x).
    Proof.
      intro p.
      assert (e : x = zero).
      { apply square_zero. intro q. apply (PositiveCone.excludes_zero P).
        exact (transport (λ t ↦ HProp.carrier (pos t)) (CommutativeRing.add_neg R _)
          (PositiveCone.sum P _ _ q p)). }
      revert p. rewrite e. rewrite (times_zero R _). rewrite (neg_zero R).
      exact (PositiveCone.excludes_zero P).
    Defined.
    Definition sum (x y : R) (p : nonnegative x) (q : nonnegative y) : nonnegative (plus x y).
    Proof.
      intro h. pose (a := transport (λ t ↦ HProp.carrier (pos t)) (neg_add R x y) h).
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (LinearOrderStructure.split_sum L _ _ a)).
      intros [b|b]. exact (p b). exact (q b).
    Defined.
    Definition vanishing (x y : R) (p : nonnegative x) (q : nonnegative y)
      (h : plus x y = zero) : x = zero.
    Proof.
      apply (LinearOrderStructure.tight L). 2: exact p.
      intro s. apply q.
      assert (e : x = opp y).
      { exact (group_cancel_left (additive_group R) y x (opp y)
          (CommutativeRing.add_comm R _ _ · h · (CommutativeRing.add_neg R _)⁻¹)%_eq). }
      exact (transport (λ t ↦ HProp.carrier (pos t)) e s).
    Defined.
    Definition component (x y : R) (h : plus (times x x) (times y y) = zero) : x = zero.
    Proof.
      apply square_zero. intro p. apply (PositiveCone.excludes_zero P).
      exact (transport (λ t ↦ HProp.carrier (pos t))
        (vanishing _ _ (square x) (square y) h) p).
    Defined.
  End Laws.
End Squares.
