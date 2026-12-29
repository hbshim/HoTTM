(** * The order of the real ring is the order of cuts *)
From HoTTM.Mathematics.Analysis Require Export SignedProduct.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation O := Ground.zero.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation pos := PositiveProduct.positive.
Module RealOrder.
  Import RealRing.
  Monomorphic Definition cone : PositiveCone RealRing.ring.
  Proof.
    refine '(@PositiveCone.literal RealRing.ring {| positive := pos; excludes_zero := reflexive O;
      contains_one := GroundProduct.positive_one; sum := _; product := _ |}).
    - intros x y s t. refine '(intro_sum x y s t _).
      rewrite (Ground.add_zero O). exact (reflexive _).
    - intros x y s t. change (HProp.carrier (pos (mul x y))).
      rewrite (mul_nn x y (PositiveProduct.weak x s) (PositiveProduct.weak y t)).
      exact (PositiveProduct.strictly x y s t).
  Defined.
  Definition sign (x : D) : Order.sign cone x.
  Proof.
    destruct (lem (pos x)) as [p|p]. exact (Sum.inr (Sum.inl p)).
    destruct (PositiveProduct.cases (neg x) (Differences.nonpositive x p)) as [h|h].
    - exact (Sum.inr (Sum.inr h)).
    - exact (Sum.inl ((involution x)⁻¹ · ap neg h · negate_zero)%_eq).
  Defined.
  Monomorphic Definition linear := Order.linear_of_sign cone sign.
  Definition strict (x y : D) : Order.lt cone x y = Dedekind.lt x y.
  Proof.
    apply hprop_ext. refine '(_, _).
    - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a [b [[u v] h]]].
      apply ptr. exists (-a). refine '(u, lower_le y _ v).
      pose (k := Ground.plus_le (-a) h).
      rewrite (Ground.add_zero (-a)) in k.
      exact (transport (λ z ↦ HProp.carrier (-a ≤ z)) (@Order.cancel_opp RationalScale.ring a b) k).
    - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a [u v]].
      refine '(intro_sum (neg x) y (a := -a) (b := a) _ v _).
      + change (HProp.carrier (Dedekind.upper x (-(-a)))). rewrite (Ground.double a). exact u.
      + rewrite (Ground.swap (-a) a). rewrite (Ground.cancel a). exact (reflexive _).
  Qed.
  (** For cut inclusion, round the given lower point before asking the
      second cut to locate the gap. Both eliminations target a proposition.
      This implication does not need a sign decision or the ring. *)
  (** @math [6.1.30] If $y<x$ is impossible, the lower cut of $x$ lies inside that of $y$. Round first, then use locatedness. *)
  Definition lower_inclusion (x y : D) (h : Dedekind.lt y x → Zero) :
      Dedekind.le x y.
  Proof.
    intros q u.
    refine '(PropTrunc_rec (HProp.witness (L y q)) _ (Dedekind.Real.round x q u)).
    intros [r [s v]].
    refine '(PropTrunc_rec (HProp.witness (L y q)) _ (Dedekind.Real.locate y q r s)).
    intros [p|p].
    - exact p.
    - apply disprove. apply h. apply ptr. exists r. exact (p,v).
  Qed.

  Definition weak (x y : D) : Order.le cone x y = Dedekind.le x y.
  Proof.
    unfold Order.le. rewrite (strict y x). apply hprop_ext. refine '(_, _).
    - exact (lower_inclusion x y).
    - intros p w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [a [u v]].
      exact (reflexive _ (Dedekind.separated y _ _ (p _ v) u)).
  Qed.
End RealOrder.
