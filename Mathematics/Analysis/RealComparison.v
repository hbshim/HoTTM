(** * Comparing regular rational approximations with Dedekind cuts *)
From HoTTM.Mathematics Require Export Analysis.Cauchy Analysis.Locators.
From HoTTM.Mathematics Require Import SetsAndEmbeddings MapRelations UnivalentFamilies.
Import RationalScale.
Local Open Scope enclosure_scope.
Local Open Scope subset_scope.
Local Opaque RationalScale.line.

Module RealComparison.
  Local Notation C := Cauchy.Real.Real.
  Local Notation D := Dedekind.Real.Real.
  Local Notation A := Cauchy.Approximation.Approximation.
  Local Notation lo := Cauchy.Approximation.lower.
  Local Notation hi := Cauchy.Approximation.upper.
  Local Notation L := Cauchy.Real.lower.
  Local Notation M := Dedekind.Real.lower.
  Local Notation B := Cauchy.bounds.

  Definition decide (a : A) (p q : Q) (s : p < q) :
    Sum (B a p) (Dedekind.upper_side (B a) q).
  Proof.
    pose (e := between p q s).
    destruct (decide_lt p (lo a e)) as [h|h].
    - exact (Sum.inl (Cauchy.lower_intro a e p h)).
    - apply Sum.inr. apply (Dedekind.upper_intro (L := B a) (r := hi a e)).
      + refine '(mixed_right (Cauchy.Approximation.thin a e) _).
        intro t. apply h. apply (shift_reflect e).
        exact (transport (λ u ↦ HProp.carrier (u < shift (lo a e) e)) (close p q s)⁻¹%_eq t).
      + exact (Cauchy.upper_excludes a e).
  Defined.

  Definition on_names (x : C) (P : Subset Q → HProp) (h : ∏ a : A, P (B a)) : P (L x).
  Proof.
    refine '(PropTrunc_rec (HProp.witness (P (L x))) _ (Cauchy.Real.witness x)).
    intros [a e]. exact (transport (λ t ↦ HProp.carrier (P t)) e (h a)).
  Defined.

  (** @math [6.2.30] Read a Cauchy real as a Dedekind cut. *)
  Definition compare (x : C) : D.
  Proof.
    refine 'Dedekind.Real.literal {| lower := L x;
      has_lower := on_names x Dedekind.inhabited _;
      has_bound := on_names x Dedekind.bounded _;
      down := on_names x Dedekind.downward _;
      round := on_names x Dedekind.rounded _;
      locate := on_names x Dedekind.located _ |}.
    - intro a. exact (ptr (@Sig.pair _ (λ t ↦ HProp.carrier (B a t)) (below (lo a unit))
        (Cauchy.lower_intro a unit _ (below_lt _)))).
    - intro a. exact (ptr (@Sig.pair _ (λ t ↦ B a t → Zero) (hi a unit)
        (Cauchy.upper_excludes a unit))).
    - intros a p q s w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
      exact (Cauchy.lower_intro a i p (trans s h)).
    - intros a p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
      exact (ptr (@Sig.pair _ (λ t ↦ (p < t) × B a t) (midpoint p (lo a i))
        (midpoint_left _ _ h,Cauchy.lower_intro a i _ (midpoint_right _ _ h)))).
    - intros a p q s. exact (ptr (decide a p q s)).
  Defined.
  Definition locator (a : A) : Locator (compare (Cauchy.limit a)).
  Proof.
    intros p q s. destruct (decide a p q s) as [h|h].
    - exact (Sum.inl (Locators.from_lower (compare (Cauchy.limit a)) p h)).
    - exact (Sum.inr (Locators.from_upper (compare (Cauchy.limit a)) q h)).
  Defined.
  (** @math [6.2.40] Equality of cuts detects equality of Cauchy reals. *)
  Definition injective (x y : C) (h : compare x = compare y) : x = y :=
    Cauchy.ext x y (ap M h).
  Definition embedding := injective_embedding_set compare injective Dedekind.carrier_set.
  Definition rational (q : Q) : compare (Cauchy.rational q) = Dedekind.rational q.
  Proof.
    apply Dedekind.ext.
    - intros p w. refine '(PropTrunc_rec (HProp.witness (p < q)) _ w). intros [e h]. exact h.
    - intros p h. exact (Cauchy.lower_intro (Cauchy.constant q) unit p h).
  Defined.
  Definition order (x y : C) : Cauchy.le x y = Dedekind.le (compare x) (compare y) := refl _.
  Definition strict (x y : C) : Cauchy.lt x y = Dedekind.lt (compare x) (compare y).
  Proof.
    apply hprop_ext. refine '(_, _).
    - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [p [h k]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.round (compare y) p k)).
      intros [q [s u]]. exact (ptr (@Sig.pair _
        (λ t ↦ Dedekind.upper (compare x) t × L y t) q
        (Dedekind.upper_intro (L := L x) s h,u))).
    - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [p [h k]].
      exact (ptr (@Sig.pair _ (λ t ↦ (L x t → Zero) × L y t) p
        (λ a ↦ reflexive p (Dedekind.separated (compare x) _ _ a h),k))).
  Defined.

  (** A coherent family of strict brackets is sufficient. The inverse
      needs only mere existence of the whole family. *)
  Prod Inductive Interval (F G : Subset Q) (e : E) :=
    lower : Q;
    upper : Q;
    left : F lower;
    right : G upper;
    thin : upper < shift lower e.
  Definition supplies (x : D) := ∏ e : E, Interval (M x) (Dedekind.upper x) e.
  Definition approximate (x : D) (b : supplies x) : A :=
    Cauchy.Approximation.literal {| lower := λ e ↦ Interval.lower (b e);
      upper := λ e ↦ Interval.upper (b e);
      coherent := λ i j p ↦ reflexive _ (trans p (Dedekind.separated x _ _
        (Interval.left (b i)) (Interval.right (b j))));
      thin := λ e ↦ Interval.thin (b e) |}.
  Definition recovers (x : D) (b : supplies x) : B (approximate x b) = M x.
  Proof.
    apply subset_ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (M x q)) _ w). intros [i h].
      exact (Dedekind.Real.down x q _ h (Interval.left (b i))).
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.round x p w)).
      intros [q [s h]]. pose (e := between p q s).
      apply (Cauchy.lower_intro _ e). apply (shift_reflect e).
      refine '(trans _ (Interval.thin (b e))).
      exact (transport (λ t ↦ HProp.carrier (t < Interval.upper (b e)))
        (close p q s)⁻¹%_eq (Dedekind.separated x _ _ h (Interval.right (b e)))).
  Defined.
  (** @math [6.2.50] Mere existence of a family of brackets suffices to return a Cauchy real. *)
  Definition inverse (x : D) (h : PropTrunc (supplies x)) : C.
  Proof.
    refine 'Cauchy.Real.literal {| lower := M x; witness := _ |}.
    refine '(PropTrunc_rec prop_trunc_is_prop _ h). intro b.
    exact (ptr (@Sig.pair _ (λ a ↦ B a = M x) (approximate x b) (recovers x b))).
  Defined.
  Definition inverse_law (x : D) (h : PropTrunc (supplies x)) : compare (inverse x h) = x :=
    Dedekind.ext (compare (inverse x h)) x (subset_refl _) (subset_refl _).
  Definition equivalence (h : ∏ x, PropTrunc (supplies x)) : C ≃ D.
  Proof.
    equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := compare;
      inverse := λ x ↦ inverse x (h x); unit := _; counit := λ x ↦ inverse_law x (h x) |}.
    intro x. exact (Cauchy.ext x (inverse (compare x) (h (compare x))) (refl (L x))).
  Defined.
  Definition carrier_eq (h : ∏ x, PropTrunc (supplies x)) : C = D := ua (equivalence h).
  Definition lower_transport (h : ∏ x, PropTrunc (supplies x)) :
    transport (λ T : Type ↦ T → Subset Q) (carrier_eq h) L = M :=
    transport_arrow_ua (equivalence h) L.
End RealComparison.
