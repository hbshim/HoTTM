(** * Countable bases and sequential completeness *)
From HoTTM.Mathematics.Topology Require Export MetricConvergence.
From HoTTM.Mathematics.Analysis Require Import DyadicPrecision.
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.
Local Open Scope subset_scope.
Local Open Scope metric_scope.
Local Notation P := RealOrder.cone.
Local Notation O := (CommutativeRing.zero RealRing.ring).
Local Notation Q := RationalScale.Q.
Local Notation qlt := RationalScale.lt.

(** The dyadic errors in the bisection construction are independent of
    the point being approximated. Use them as a fixed scale of radii. *)
Local Definition dyadics :
  ∑ d : ℕ → Q, (∏ n, qlt Ground.zero (d n)) ×
    ((∏ q, qlt Ground.zero q → exists_merely (λ n ↦ qlt (d n) q)) ×
     (∏ n, qlt (d (Nat.succ n)) (d n))).
Proof.
  refine '(@Sig.pair _ _ SqrtTwo.error _). refine '(_, _).
  - exact (λ n ↦ (Order.lt_zero RationalScale.cone _).2 (DyadicPrecision.error_positive n)).
  - refine '(_, _).
    + intros q h. exact (DyadicPrecision.small (q,(Order.lt_zero RationalScale.cone q).1 h)).
    + exact DyadicPrecision.decrease.
Defined.

(** Share the fixed rational instance between the radius and its bounds. *)
Local Monomorphic Definition scale := dyadics.
Definition dyadic : ℕ → Q := scale.1.
Definition dyadic_positive (n : ℕ) : qlt Ground.zero (dyadic n) := scale.2.1 n.
Definition dyadic_small (q : Q) (h : qlt Ground.zero q) :
  exists_merely (λ n ↦ qlt (dyadic n) q) := scale.2.2.1 q h.
Definition dyadic_decrease (n : ℕ) : qlt (dyadic (Nat.succ n)) (dyadic n) :=
  scale.2.2.2 n.

Local Opaque RationalScale.line Order.lt RealRing.mul CutAddition.neg CutAddition.add.
Local Opaque metric_topology dyadic.

Definition rational_radius (q : Q) (p : qlt Ground.zero q) : Radius :=
  (Dedekind.rational q, transport HProp.carrier (RealOrder.strict O _)⁻¹%_eq
    (Locators.from_lower (Dedekind.rational q) Ground.zero p)).

Definition dyadic_radius (n : ℕ) := rational_radius _ (dyadic_positive n).

Definition dyadic_refinement (r : Radius) :
  exists_merely (λ n ↦ (dyadic_radius n).1 < r.1).
Proof.
  pose (h := transport HProp.carrier (RealOrder.strict O _) r.2).
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [q [u v]].
  pose (p := Locators.to_lower (Dedekind.rational q) Ground.zero (Locators.from_upper O q u)).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (dyadic_small q p)). intros [n a].
  apply ptr. refine '(@Sig.pair _ _ n _).
  exact (transport HProp.carrier (RealOrder.strict _ _)⁻¹%_eq
    (Locators.from_lower r.1 _ (Dedekind.Real.down r.1 _ _ a v))).
Defined.

Definition dyadic_base {X} (d : Pseudometric X) (x : X) :
  is_neighborhood_base (metric_topology d) x (λ n ↦ metric_ball d x (dyadic_radius n)).
Proof.
  refine '((λ n ↦ ball_center d x (dyadic_radius n)), _). intro U. refine '(_, _).
  - intro u. refine '(PropTrunc_rec prop_trunc_is_prop _ ((metric_neighborhood d x U).1 u)).
    intros [r s]. refine '(PropTrunc_rec prop_trunc_is_prop _ (dyadic_refinement r)). intros [n p].
    exact (basic_intro (λ j ↦ metric_ball d x (dyadic_radius j)) n (ball_center d x _)
      (λ y a ↦ s y (Order.transitive P a p))).
  - intro u. refine '(PropTrunc_rec prop_trunc_is_prop _ u). intros [n [a s]].
    exact (local_intro (metric_ball_open d x _) a s).
Defined.

(** @math [8.1.50] Dyadic radii give a countable local base. *)
Definition metric_first_countable {X} (d : Pseudometric X) : first_countable (metric_topology d) :=
  λ x ↦ ptr (@Sig.pair _ _ (λ n ↦ metric_ball d x (dyadic_radius n)) (dyadic_base d x)).

Definition dyadic_tail (r : Radius) :
  exists_merely (λ i ↦ ∏ j, later sequence_direction i j → (dyadic_radius j).1 < r.1).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (dyadic_refinement r)). intros [i a].
  apply ptr. refine '(@Sig.pair _ _ i _). intros j h.
  refine '(PropTrunc_rec (HProp.witness ((dyadic_radius j).1 < r.1)) _ h).
  intros [k q].
  refine '(transport (λ m ↦ HProp.carrier ((dyadic_radius m).1 < r.1)) q _). clear q.
  elim k using Nat.Nat_rect.
  - rewrite (add_zero i). exact a.
  - intros n u. rewrite (add_succ i n). refine '(Order.transitive P _ u).
    refine '(transport HProp.carrier (RealOrder.strict _ _)⁻¹%_eq _).
    exact (Locators.from_lower (Dedekind.rational (dyadic _)) _ (dyadic_decrease _)).
Defined.

(** A sample supplies simultaneous centers. For a single precision the
    Cauchy condition gives a small member, but the centers for the whole
    sequence do not follow by independently eliminating truncations. *)
Section Samples.
  Context {X : Type} (d : Pseudometric X).

  (** @math [8.3.40] Choose centers $p_n$ so the ball of dyadic radius about $p_n$ belongs to the filter. *)
  Definition metric_samples (F : Filter X) (p : ℕ → X) :=
    ∏ n, belongs F (metric_ball d (p n) (dyadic_radius n)).

  (** @math [8.3.50] These centers form a Cauchy sequence. *)
  Definition samples_cauchy {F : Filter X} {p : ℕ → X} (s : metric_samples F p) :
    metric_cauchy d sequence_direction p.
  Proof.
    intro r. refine '(PropTrunc_rec prop_trunc_is_prop _ (radius_for_two_steps r)).
    intros [t b]. refine '(PropTrunc_rec prop_trunc_is_prop _ (dyadic_tail t)). intros [i k].
    apply ptr. refine '(@Sig.pair _ _ i _). intros j l u v.
    refine '(PropTrunc_rec (HProp.witness (metric_ball d (p j) r (p l))) _
      (Filter.proper F (Filter.inter F (s j) (s l)))). intros [y [a c]].
    exact (Order.mixed P RealOrder.linear (Pseudometric.triangle d (p j) y (p l))
      (b _ _ (Order.transitive P a (k j u)) (Order.transitive P (ball_symmetry d c) (k l v)))).
  Defined.

  Definition samples_limit {F : Filter X} {p : ℕ → X} (s : metric_samples F p)
    {x : X} (l : metric_limit d sequence_direction p x) : filter_limit (metric_topology d) F x.
  Proof.
    apply ((metric_filter_limit d F x).2). intro r.
    pose (H := HProp.witness (belongs F (metric_ball d x r))).
    refine '(PropTrunc_rec H _ (radius_for_two_steps r)). intros [t b].
    refine '(PropTrunc_rec H _ (dyadic_tail t)). intros [i u].
    refine '(PropTrunc_rec H _ (l t)). intros [j v].
    refine '(PropTrunc_rec H _ (Direction.directed sequence_direction i j)). intros [k [h a]].
    refine '(Filter.upward F _ (s k)). intros y c.
    exact (Order.mixed P RealOrder.linear (Pseudometric.triangle d x (p k) y)
      (b _ _ (v k a) (Order.transitive P c (u k h)))).
  Defined.

  (** @math [8.3.60] For the converse, add mere existence of such a sequence of centers for each Cauchy filter. *)
  Definition metric_completeness :
    complete (metric_uniformity d) ↔
      (metric_complete d × (∏ F, cauchy (metric_uniformity d) F → exists_merely (metric_samples F))).
  Proof.
    refine '(_, _).
    - intro c. refine '(complete_metric_sequences d c, _). intros F k.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (c F k)). intros [x l].
      pose (h := transport (λ T ↦ filter_limit T F x) (metric_uniform_topology d)⁻¹%_eq l).
      apply ptr. refine '(@Sig.pair _ _ (λ _ ↦ x) _).
      exact (λ n ↦ (metric_filter_limit d F x).1 h (dyadic_radius n)).
    - intros [c m] F k. refine '(PropTrunc_rec prop_trunc_is_prop _ (m F k)). intros [p s].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (c p (samples_cauchy s))). intros [x l].
      apply ptr. refine '(@Sig.pair _ _ x _).
      exact (transport (λ T ↦ filter_limit T F x) (metric_uniform_topology d) (samples_limit s l)).
  Defined.
End Samples.
