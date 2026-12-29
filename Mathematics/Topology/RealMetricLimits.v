(** * Rational error bounds and completeness of the real line *)
From HoTTM.Mathematics.Topology Require Export RealMetric.
From HoTTM.Mathematics.Analysis Require Import Completeness.
Local Open Scope metric_scope.
Local Notation D := Dedekind.Real.Real.
Local Notation R := RealRing.ring.
Local Notation P := RealOrder.cone.
Local Notation O := (CommutativeRing.zero R).
Local Notation diff := (@Order.difference R).
Local Notation Q := RationalScale.Q.
Local Notation E := RationalScale.E.
Local Notation incl := Dedekind.rational.
Local Notation lower := Dedekind.Real.lower.

(** Evaluate a rational tolerance by translating the origin. This is the
    only place that needs the concrete definition of a precision. *)
Definition error_size (e : E) : Q := RationalScale.shift Ground.zero e.

Local Definition shift_add (q : Q) (e : E) :
  RationalScale.shift q e = CommutativeRing.add RationalScale.ring q (error_size e) :=
  ap (CommutativeRing.add RationalScale.ring q) (Ground.zero_add e.1)⁻¹%_eq.

Local Opaque RationalScale.line Order.lt RealRing.mul CutAddition.neg CutAddition.add.

Definition error_radius (e : E) : Radius :=
  (incl (error_size e), transport HProp.carrier (RealOrder.strict O _)⁻¹%_eq
    (Locators.from_lower (incl (error_size e)) Ground.zero (RationalScale.advance Ground.zero e))).

Definition error_refinement (r : Radius) :
  exists_merely (λ e ↦ (error_radius e).1 < r.1).
Proof.
  pose (w := transport HProp.carrier (RealOrder.strict O _) r.2).
  refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [q [a b]].
  pose (h := Locators.to_lower (incl q) Ground.zero (Locators.from_upper O q a)).
  apply ptr. refine '(@Sig.pair _ _ (RationalScale.between Ground.zero q h) _).
  refine '(transport HProp.carrier (RealOrder.strict _ _)⁻¹%_eq _).
  apply Locators.from_lower.
  exact (transport (λ t ↦ HProp.carrier (lower r.1 t)) (RationalScale.close _ _ h)⁻¹%_eq b).
Defined.

Local Definition reflect_shift (t x y : D) (h : t + x < t + y) : x < y :=
  transport (λ z ↦ HProp.carrier (x < z)) (@Order.cancel_opp R t y)
    (transport (λ z ↦ HProp.carrier (z < diff (t + y) t)) (@Order.cancel_opp R t x)
      (Order.translate P (CommutativeRing.neg R t) _ _ h)).

Local Definition difference_bound (x y t : D) : diff x y ≤ t ↔ x ≤ y + t.
Proof.
  refine '(_, _).
  - intros h p. apply h. apply (reflect_shift y). rewrite (@Order.cancel R y x). exact p.
  - intros h p. apply h.
    exact (transport (λ z ↦ HProp.carrier (y + t < z)) (@Order.cancel R y x)
      (Order.translate P y _ _ p)).
Defined.

(** Moving the rational test point by e is equivalent to translating
    the cut by the embedded error. *)
Local Definition lower_shift (y : D) (p : Q) (e : E) :
  lower (y + (error_radius e).1) (RationalScale.shift p e) ↔ lower y p.
Proof.
  pose (t := (error_radius e).1).
  assert (q : incl (RationalScale.shift p e) = t + incl p).
  { exact (ap incl (shift_add p e) · CutAddition.rational_add p (error_size e)
       · CommutativeRing.add_comm R _ _)%_eq. }
  refine '(_, _).
  - intro h. apply Locators.to_lower.
    refine '(transport HProp.carrier (RealOrder.strict _ _) _). apply (reflect_shift t).
    rewrite q⁻¹%_eq. rewrite (CommutativeRing.add_comm R t y).
    exact (transport HProp.carrier (RealOrder.strict _ _)⁻¹%_eq (Locators.from_lower _ _ h)).
  - intro h. apply Locators.to_lower.
    refine '(transport HProp.carrier (RealOrder.strict _ _) _). rewrite q.
    rewrite (CommutativeRing.add_comm R y _).
    exact (Order.translate P t _ _
      (transport HProp.carrier (RealOrder.strict _ _)⁻¹%_eq (Locators.from_lower y p h))).
Defined.

Definition real_within (e : E) (x y : D) :
  RealLimits.within e x y ↔ diff x y ≤ (error_radius e).1.
Proof.
  refine '(_, _).
  - intro h. apply ((difference_bound x y _).2).
    refine '(transport HProp.carrier (RealOrder.weak _ _)⁻¹%_eq _). intros q a.
    pose (p := RationalScale.retreat q e).
    pose (k := RationalScale.restore q e).
    refine '(transport (λ t ↦ HProp.carrier (lower (y + (error_radius e).1) t)) k _).
    apply ((lower_shift y p e).2). apply h.
    exact (transport (λ t ↦ HProp.carrier (lower x t)) k⁻¹%_eq a).
  - intros h p a. apply ((lower_shift y p e).1).
    pose (w := (difference_bound x y _).1 h).
    exact (transport HProp.carrier (RealOrder.weak _ _) w _ a).
Defined.

Local Definition distance_criterion (e : E) (x y : D) :
  RealLimits.close_at e x y ↔ real_distance x y ≤ (error_radius e).1.
Proof.
  pose (b := RealDistance.bounded (diff y x) (error_radius e).1).
  refine '(_, _).
  - intros [s t]. apply b.2. rewrite (@Order.opposite R x y).
    exact ((real_within e y x).1 t,(real_within e x y).1 s).
  - intro h. pose (u := b.1 h). rewrite (@Order.opposite R x y) in u.
    exact ((real_within e x y).2 u.2,(real_within e y x).2 u.1).
Defined.

(** Fix the rational and real instances once. The following comparisons
    only need this bound and never need to expand the scalar norm. *)
Monomorphic Definition real_distance_bound := distance_criterion.

(** Strict metric tests and closed rational estimates agree in the limit.
    In one direction keep the given tolerance. In the other use a rational
    tolerance strictly below the requested radius. *)
Section Comparison.
  Context (d : Pseudometric D)
    (bounds : ∏ e x y, RealLimits.close_at e x y ↔ distance d x y ≤ (error_radius e).1).
  Local Definition cauchy_test (p : ℕ → D) :
    metric_cauchy d sequence_direction p ↔ RealLimits.cauchy p.
  Proof.
    refine '(_, _).
    - intros h e. refine '(PropTrunc_rec prop_trunc_is_prop _ (h (error_radius e))).
      intros [n k]. apply ptr. refine '(@Sig.pair _ _ n _). intros i j a b.
      exact ((bounds e _ _).2 (Order.weak P (k i j (ptr a) (ptr b)))).1.
    - intros h r. refine '(PropTrunc_rec prop_trunc_is_prop _ (error_refinement r)).
      intros [e v]. refine '(PropTrunc_rec prop_trunc_is_prop _ (h e)). intros [n k].
      apply ptr. refine '(@Sig.pair _ _ n _). intros i j a b.
      pose (H := HProp.witness (distance d (p i) (p j) < r.1)).
      refine '(PropTrunc_rec H _ a). intro u. refine '(PropTrunc_rec H _ b). intro w.
      exact (Order.mixed P RealOrder.linear
        ((bounds e _ _).1 (k i j u w,k j i w u)) v).
  Defined.

  Local Definition limit_test (p : ℕ → D) (x : D) :
    metric_limit d sequence_direction p x ↔ RealLimits.converges p x.
  Proof.
    refine '(_, _).
    - intros h e. refine '(PropTrunc_rec prop_trunc_is_prop _ (h (error_radius e))).
      intros [n k]. apply ptr. refine '(@Sig.pair _ _ n _). intros i a.
      exact ((bounds e (p i) x).2 (Order.weak P (ball_symmetry d (k i (ptr a))))).
    - intros h r. refine '(PropTrunc_rec prop_trunc_is_prop _ (error_refinement r)).
      intros [e v]. refine '(PropTrunc_rec prop_trunc_is_prop _ (h e)). intros [n k].
      apply ptr. refine '(@Sig.pair _ _ n _). intros i a.
      refine '(PropTrunc_rec (HProp.witness (metric_ball d x r (p i))) _ a). intro u.
      apply (ball_symmetry d).
      exact (Order.mixed P RealOrder.linear ((bounds e _ _).1 (k i u)) v).
  Defined.

  Local Definition sequence_test (p : ℕ → D) (x : D) :
    sequence_limit (metric_topology d) p x ↔ RealLimits.converges p x.
  Proof.
    pose (a := metric_sequence_limit d p x).
    pose (b := limit_test p x). exact (b.1 ∘ a.1,a.2 ∘ b.2).
  Defined.

  Local Definition completeness : metric_complete d.
  Proof.
    intros p k. pose (c := (cauchy_test p).1 k).
    apply ptr. refine '(@Sig.pair _ _ (RealLimits.limit p c) _).
    exact ((limit_test p _).2 (RealLimits.complete p c)).
  Defined.

End Comparison.

Definition real_metric_cauchy (p : ℕ → D) :
  metric_cauchy real_metric sequence_direction p ↔ RealLimits.cauchy p :=
  cauchy_test real_metric real_distance_bound p.

Definition real_metric_limit (p : ℕ → D) (x : D) :
  metric_limit real_metric sequence_direction p x ↔ RealLimits.converges p x :=
  limit_test real_metric real_distance_bound p x.

Definition real_sequence_limit (p : ℕ → D) (x : D) :
  sequence_limit (metric_topology real_metric) p x ↔ RealLimits.converges p x :=
  sequence_test real_metric real_distance_bound p x.

(** @math [8.4.30] The real metric is sequentially complete. *)
Definition real_metric_complete : metric_complete real_metric :=
  completeness real_metric real_distance_bound.

(** No change of threshold or loss of the non-strict error bound. *)
(** @math [8.4.40] A closed tail estimate from $N$ gives $d(x_i,x)\le\varepsilon$ for every $i\ge N$. Use a smaller tolerance for an open ball. *)
Definition real_metric_error (p : ℕ → D) (c : RealLimits.cauchy p)
  {e : E} {n : ℕ} (t : RealLimits.tail p e n) (i : ℕ) (h : nat_le n i) :
  real_distance (p i) (RealLimits.limit p c) ≤ (error_radius e).1 :=
  (real_distance_bound e _ _).1 (RealLimits.error p c t i h).
