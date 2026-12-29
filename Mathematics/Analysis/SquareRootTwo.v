(** * The positive square root of two in both presentations

    At a gap q < r, refine until the interval is shorter than r − q.
    If q is strictly below the lower endpoint, return the left answer.
    Otherwise the upper endpoint is strictly below r. *)
From HoTTM.Mathematics.Analysis Require Export DyadicPrecision RealComparison.
Module SquareRootTwo.
  Import RationalScale.
  Local Open Scope enclosure_scope.
  Local Open Scope subset_scope.
  Monomorphic Definition two : Q := SqrtTwo.two.
  Local Notation M := (CommutativeRing.mul RationalScale.ring).
  Prod Inductive Enclosures :=
    left : ℕ → Q;
    right : ℕ → Q;
    modulus : E → ℕ;
    consistent : ∏ i j, left i ≤ right j;
    error : ∏ e, right (modulus e) < shift (left (modulus e)) e;
    squares : ∏ n, (M (left n) (left n) ≤ two) × (two ≤ M (right n) (right n)).

  Local Definition certified (a : ℕ → Fraction) (v : ∏ n, SqrtTwo.straddles (a n))
    (m : E → ℕ)
    (c : ∏ i j, SqrtTwo.lower_at (a i) ≤ SqrtTwo.upper_at (a j))
    (t : ∏ e, SqrtTwo.upper_at (a (m e)) < shift (SqrtTwo.lower_at (a (m e))) e) : Enclosures :=
    Enclosures.literal {| left := λ n ↦ SqrtTwo.lower_at (a n); right := λ n ↦ SqrtTwo.upper_at (a n);
      modulus := m; consistent := c; error := t; squares := v |}.
  Monomorphic Definition bisection := certified SqrtTwo.state SqrtTwo.squares
    DyadicPrecision.index DyadicPrecision.coherent DyadicPrecision.thin.
  Definition lower := Enclosures.left bisection.
  Definition upper := Enclosures.right bisection.
  Definition index := Enclosures.modulus bisection.
  Definition coherent := Enclosures.consistent bisection.
  Definition thin := Enclosures.error bisection.
  Local Opaque bisection.
  Local Opaque RationalScale.line.
  Definition approximation :=
    Cauchy.Approximation.literal {| lower := λ e ↦ lower (index e);
      upper := λ e ↦ upper (index e); coherent := λ i j ↦ coherent _ _; thin := thin |}.
  Definition cauchy := Cauchy.limit approximation.
  Definition cut : Subset Q := λ q ↦ exists_merely (λ n ↦ q < lower n).
  Definition agreement : Cauchy.bounds approximation = cut.
  Proof.
    apply subset_ext.
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [e h].
      exact (ptr (@Sig.pair _ (λ n ↦ HProp.carrier (q < lower n)) (index e) h)).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [n h].
      pose (e := between q (lower n) h).
      apply (Cauchy.lower_intro _ e). apply (shift_reflect e).
      exact (transport (λ t ↦ HProp.carrier (t < shift (lower (index e)) e))
        (close q (lower n) h)⁻¹%_eq (mixed (coherent n (index e)) (thin e))).
  Defined.
  Definition dedekind : Dedekind.Real.Real.
  Proof.
    pose (x := RealComparison.compare cauchy).
    refine 'Dedekind.Real.literal {| lower := cut; has_lower := _; has_bound := _;
      down := _; round := _; locate := _ |}.
    - exact (transport (λ L ↦ HProp.carrier (Dedekind.inhabited L)) agreement (Dedekind.Real.has_lower x)).
    - exact (transport (λ L ↦ HProp.carrier (Dedekind.bounded L)) agreement (Dedekind.Real.has_bound x)).
    - exact (transport (λ L ↦ HProp.carrier (Dedekind.downward L)) agreement (Dedekind.Real.down x)).
    - exact (transport (λ L ↦ HProp.carrier (Dedekind.rounded L)) agreement (Dedekind.Real.round x)).
    - exact (transport (λ L ↦ HProp.carrier (Dedekind.located L)) agreement (Dedekind.Real.locate x)).
  Defined.
  (** @math [6.4.40] The Cauchy name and the cut specify the same real. *)
  Definition comparison : RealComparison.compare cauchy = dedekind.
  Proof.
    apply Dedekind.ext.
    - change (HProp.carrier (Cauchy.bounds approximation ⊆ cut)). rewrite agreement. exact (subset_refl _).
    - change (HProp.carrier (cut ⊆ Cauchy.bounds approximation)). rewrite agreement. exact (subset_refl _).
  Defined.
  (** Map the two proofs separately, so transporting along [comparison]
      cannot obstruct computation of the outer sum constructor. *)
  (** @math [6.4.30] The executable choice for $\sqrt2$. On the gap $(1,2)$ it picks $\sqrt2<2$. *)
  Definition locator : Locator dedekind.
  Proof.
    intros q r p. destruct (RealComparison.locator approximation q r p) as [h|h].
    - apply Sum.inl. exact (transport (λ x ↦ HProp.carrier (Dedekind.lt (Dedekind.rational q) x))
        comparison h).
    - apply Sum.inr. exact (transport (λ x ↦ HProp.carrier (Dedekind.lt x (Dedekind.rational r)))
        comparison h).
  Defined.
End SquareRootTwo.
