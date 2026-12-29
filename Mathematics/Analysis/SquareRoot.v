(** * The nonnegative square root, extended by zero below zero *)
From HoTTM.Mathematics.Analysis Require Export SquareDensity RealField.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Opaque RealRing.mul.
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
Module RealRoot.
  Local Notation nn := PositiveProduct.nonnegative.
  Local Notation M := RealRing.mul.
  Definition lower (x : D) (q : Q) :=
    merely (Sum (q < O) (∑ a, (q < a) × (O < a) × L x (a * a))).
  Definition intro (x : D) {q a : Q} (h : q < a) (p : O < a) (w : L x (a * a)) : lower x q.
  Proof. apply ptr. apply Sum.inr. exists a. exact ((h,p),w). Defined.
  Definition sqrt (x : D) : D.
  Proof.
    refine '(cut (lower x) _ _ _ _).
    - apply ptr. exists (below O). exact (ptr (Sum.inl (below_lt O))).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (PositiveProduct.ceiling x)).
      intros [b [p u]]. apply ptr. exists (b + I). intro w.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [k|[a [[s t] r]]].
      + exact (Ground.weak (GroundProduct.plus p GroundProduct.positive_one) k).
      + exact (reflexive b (trans (SquareDensity.large p)
          (trans (SquareDensity.monotone (GroundProduct.plus p GroundProduct.positive_one) s)
            (Dedekind.separated x _ _ r u)))).
    - intros q r s w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [k|[a [[h p] v]]].
      + exact (ptr (Sum.inl (trans s k))).
      + exact (intro x (trans s h) p v).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [k|[a [[h p] v]]].
      + apply ptr. exists (midpoint q O).
        exact (midpoint_left _ _ k,ptr (Sum.inl (midpoint_right _ _ k))).
      + apply ptr. exists (midpoint q a). exact (midpoint_left _ _ h,intro x (midpoint_right _ _ h) p v).
  Defined.
  Definition nonnegative (x : D) : nn (sqrt x) := λ q h ↦ ptr (Sum.inl h).
  Definition square_lower (x : D) {q : Q} (p : O < q) (w : L (sqrt x) q) : L x (q * q).
  Proof.
    refine '(PropTrunc_rec (HProp.witness (L x (q * q))) _ w). intros [k|[a [[h i] v]]].
    - exact (disprove (Ground.weak p k)).
    - exact (down x _ _ (SquareDensity.monotone p h) v).
  Defined.
  Definition lower_square (x : D) {q : Q} (p : O < q) (w : L x (q * q)) : L (sqrt x) q.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ w)). intros [r [u v]].
    refine '(PropTrunc_rec prop_trunc_is_prop _
      (SquareDensity.dense _ _ (GroundProduct.positive p p) u)). intros [a [[i h] j]].
    exact (intro x (SquareDensity.reflect_square i h) i (down x _ _ j v)).
  Defined.
  (** @math [6.4.10] For $x\ge0$, $(\sqrt x)^2=x$. *)
  Definition square (x : D) (s : nn x) : M (sqrt x) (sqrt x) = x.
  Proof.
    refine '(RealRing.mul_nn _ _ (nonnegative x) (nonnegative x) · _)%_eq.
    apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (L x q)) _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]]. exact (s q k).
      destruct (decide_lt a b) as [t|t].
      + exact (down x _ _ (mixed h (GroundProduct.right v t)) (square_lower x v r)).
      + exact (lower_le x (Ground.chain h (GroundProduct.mul_le u t)) (square_lower x u p)).
    - intros q w. destruct (PositiveProduct.cases x s) as [p|p].
      2: { rewrite p in w. exact (ptr (Sum.inl w)). }
      refine '(PropTrunc_rec prop_trunc_is_prop _ (PositiveProduct.above x p w)).
      intros [a [[h u] v]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ v)).
      intros [b [k l]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (SquareDensity.dense _ _ u k)).
      intros [c [[i j] m]]. pose (r := lower_square x i (down x _ _ m l)).
      exact (PositiveProduct.include (sqrt x) (sqrt x) i r i r (Ground.weak (mixed h j))).
  Qed.
  (** @math [6.4.20] For $x\ge 0$, $\sqrt{x^2}=x$. *)
  Definition of_square (x : D) (s : nn x) : sqrt (M x x) = x.
  Proof.
    refine '(ap sqrt (RealRing.mul_nn x x s s) · _)%_eq. apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (L x q)) _ w).
      intros [k|[a [[h i] v]]]. exact (s q k).
      refine '(PropTrunc_rec (HProp.witness (L x q)) _ v).
      intros [k|[b [c [[[[u p] j] r] t]]]].
      + exact (disprove (Ground.weak (GroundProduct.positive i i) k)).
      + destruct (decide_lt b a) as [e|e]. 2: exact (down x _ _ (mixed_right h e) p).
        destruct (decide_lt c a) as [g|g]. 2: exact (down x _ _ (mixed_right h g) r).
        exact (disprove (t (trans (GroundProduct.right j e) (GroundProduct.mul i g)))).
    - intros q w. destruct (decide_lt q O) as [k|k]. exact (ptr (Sum.inl k)).
      refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ w)). intros [a [h v]].
      pose (i := mixed k h).
      exact (intro (PositiveProduct.mul x x) h i (PositiveProduct.include x x i v i v (reflexive _))).
  Qed.
  Definition product_nonnegative {x y : D} (p : nn x) (q : nn y) : nn (M x y) :=
    transport (λ t ↦ HProp.carrier (nn t)) (RealRing.mul_nn x y p q)⁻¹%_eq (PositiveProduct.nonneg x y).
  Definition multiplicative (x y : D) (p : nn x) (q : nn y) :
    sqrt (M x y) = M (sqrt x) (sqrt y).
  Proof.
    refine '(_ · of_square _ (product_nonnegative (nonnegative x) (nonnegative y)))%_eq.
    apply (ap sqrt).
    exact (ap (λ z ↦ M z y) (square x p)⁻¹%_eq · ap (M (M (sqrt x) (sqrt x))) (square y q)⁻¹%_eq ·
      ring_interchange RealRing.ring (sqrt x) (sqrt x) (sqrt y) (sqrt y))%_eq.
  Qed.
End RealRoot.
