(** * Rational inclusion preserves the ordered field operations *)
From HoTTM.Mathematics.Analysis Require Export RealField.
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
Module RealEmbedding.
  Import GroundProduct.
  Local Notation M := RealRing.mul.
  Definition positive_mul (a b : Q) (u : O < a) (v : O < b) :
    incl (a * b) = PositiveProduct.mul (incl a) (incl b).
  Proof.
    apply Dedekind.ext.
    - intros p h.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (PositiveProduct.above (incl (a * b)) (positive u v) h)).
      intros [q [[k i] s]].
      assert (r : divide q v < a).
      { apply (reflect v). rewrite (cancel q v). rewrite (comm b a). exact s. }
      pose (c := midpoint (divide q v) a).
      pose (j := midpoint_left _ _ r). pose (n := trans (quotient_positive v i) j).
      refine '(PositiveProduct.include (incl a) (incl b) n (midpoint_right _ _ r)
        (quotient_positive n i) _ _).
      + change (HProp.carrier (divide q n < b)). apply (reflect n).
        rewrite (cancel q n). refine '(transport (λ z ↦ HProp.carrier (q < z)) (comm b c) _).
        exact (transport (λ z ↦ HProp.carrier (z < b * c)) (cancel q v) (mul v j)).
      + rewrite (cancel q n). exact k.
    - intros p w. refine '(PropTrunc_rec (HProp.witness (p < a * b)) _ w).
      intros [k|[c [d [[[[i f] j] g] h]]]]. exact (trans k (positive u v)).
      exact (mixed h (trans (right j f) (mul u g))).
  Qed.
  Definition both (a b : Q) (u : O < a) (v : O < b) : incl (a * b) = M (incl a) (incl b) :=
    (positive_mul a b u v · (RealRing.mul_nn _ _ (PositiveProduct.weak (incl a) u)
      (PositiveProduct.weak (incl b) v))⁻¹)%_eq.
  Definition flip (a b : Q) (h : incl ((-a) * b) = M (incl (-a)) (incl b)) :
    incl (a * b) = M (incl a) (incl b).
  Proof.
    pose (e := ((rational_neg (a * b))⁻¹ · ap incl (RingIdentities.neg_mul R a b)⁻¹%_eq · h ·
      ap (λ z ↦ M z (incl b)) (rational_neg a) · RingIdentities.neg_mul RealRing.ring (incl a) (incl b))%_eq).
    exact ((involution _)⁻¹ · ap neg e · involution _)%_eq.
  Qed.
  Definition extend (b : Q) (h : ∏ a, O < a → incl (a * b) = M (incl a) (incl b)) (a : Q) :
    incl (a * b) = M (incl a) (incl b).
  Proof.
    destruct (decide_lt O a) as [p|p]. exact (h a p).
    destruct (decide_lt a O) as [q|q].
    - apply flip. apply h. exact (transport (λ z ↦ HProp.carrier (z < -a))
        (RingIdentities.neg_zero R) (Ground.opposite q)).
    - rewrite (antisym p q).
      exact (ap incl (RingIdentities.zero_mul R b) · (RingIdentities.zero_mul RealRing.ring (incl b))⁻¹)%_eq.
  Qed.
  Definition rational_mul (a b : Q) : incl (a * b) = M (incl a) (incl b).
  Proof.
    refine '(extend b _ a). intros c p. rewrite (comm c b). rewrite (RealRing.comm (incl c) _).
    exact (extend c (λ d q ↦ both d c q p) b).
  Qed.
  Monomorphic Definition embedding : RingHom R RealRing.ring :=
    @RingHom.literal R RealRing.ring {| map := incl; preserves_zero := refl _;
      preserves_one := refl _; preserves_add := rational_add; preserves_neg := rational_neg;
      preserves_mul := rational_mul |}.
End RealEmbedding.
