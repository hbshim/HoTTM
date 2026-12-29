(** * The metric of the real line *)
From HoTTM.Mathematics.Topology Require Export MetricConvergence.
From HoTTM.Mathematics.Analysis Require Import Norms.
Local Open Scope metric_scope.
Local Opaque RationalScale.line RealRing.mul CutAddition.neg CutAddition.add Order.lt.
Local Notation D := Dedekind.Real.Real.
Local Notation R := RealRing.ring.
Local Notation O := (CommutativeRing.zero R).
Local Notation P := RealOrder.cone.
Local Notation L := RealOrder.linear.
Local Notation opp := (CommutativeRing.neg R).
Local Notation mul := (CommutativeRing.mul R).
Local Notation diff := (@Order.difference R).
Local Notation scalar := (ComplexNumbers.scalar R).

(** Restrict the norm along the scalar embedding. This way the same
    triangle inequality serves the real and complex lines. *)
Module RealDistance.
  (** @math [8.4.10] Restrict the complex norm to real scalars. *)
  Definition absolute (x : D) := ComplexNorm.norm (scalar x).

  Local Definition square (x : D) :
    ComplexNumbers.norm_squared R (scalar x) = mul x x :=
    (ap (CommutativeRing.add R (mul x x)) (RingIdentities.zero_mul R O) ·
      CommutativeRing.add_zero R _) %_eq.

  Definition nonnegative (x : D) : O ≤ absolute x :=
    transport HProp.carrier (RealOrder.weak _ _)⁻¹%_eq (ComplexNorm.positive_or_zero (scalar x)).

  Definition above (x : D) : x ≤ absolute x :=
    transport HProp.carrier (RealOrder.weak _ _)⁻¹%_eq (ComplexNorm.real_part (scalar x)).

  Definition positive_branch (x : D) (p : Dedekind.le O x) : absolute x = x :=
    (ap RealRoot.sqrt (square x) · RealRoot.of_square x p)%_eq.

  Definition opposite (x : D) : absolute (opp x) = absolute x.
  Proof.
    refine '((ap RealRoot.sqrt (square _)) · _ · (ap RealRoot.sqrt (square _))⁻¹)%_eq.
    apply (ap RealRoot.sqrt).
    exact (RingIdentities.neg_mul R x (opp x) · ap opp (RingIdentities.mul_neg R x x)
      · RingIdentities.neg_neg R _)%_eq.
  Defined.

  Definition zero : absolute O = O := positive_branch O (subset_refl _).

  Definition definite (x : D) (p : absolute x = O) : x = O :=
    ComplexNumbers.injective R _ _ (ComplexNorm.definite (scalar x) p).

  Definition triangle (x y : D) : absolute (x + y) ≤ absolute x + absolute y.
  Proof.
    refine '(transport HProp.carrier (RealOrder.weak _ _)⁻¹%_eq _).
    refine '(transport (λ z ↦ HProp.carrier (Dedekind.le (ComplexNorm.norm z)
      (absolute x + absolute y)))
      (RingHom.preserves_add (ComplexNumbers.embedding R) x y)⁻¹%_eq _).
    exact (ComplexNorm.triangle (scalar x) (scalar y)).
  Defined.

  (** The two inequalities characterize an absolute bound, including
      its endpoints. *)
  Definition bounded (a b : D) : absolute a ≤ b ↔ ((a ≤ b) × (opp a ≤ b)).
  Proof.
    refine '(_, _).
    - intro h. refine '(Order.le_trans P L (above a) h, _).
      refine '(Order.le_trans P L (above (opp a)) _). rewrite (opposite a). exact h.
    - intros [u v]. elim (Differences.signs a) using Sum.Sum_rect.
      + intro s. rewrite (positive_branch a s). exact u.
      + intro s. rewrite (opposite a)⁻¹%_eq. rewrite (positive_branch (opp a) s). exact v.
  Defined.
End RealDistance.

Local Definition absolute_difference (x y : D) := RealDistance.absolute (diff y x).

Local Definition scalar_metric : Metric D.
Proof.
  refine 'Metric.literal {| distance := absolute_difference; nonnegative := λ x y ↦ RealDistance.nonnegative _;
    diagonal := _; symmetric := _; triangle := _; separated := _ |}.
  - intro x. unfold absolute_difference. unfold Order.difference. rewrite (CommutativeRing.add_comm R (opp x) x).
    rewrite (CommutativeRing.add_neg R x). exact RealDistance.zero.
  - intros x y. exact ((RealDistance.opposite (diff y x))⁻¹ ·
      ap RealDistance.absolute (@Order.opposite R x y))%_eq.
  - intros x y z. unfold absolute_difference. rewrite (@Order.chain R x y z)⁻¹%_eq.
    exact (RealDistance.triangle _ _).
  - intros x y p. exact ((CommutativeRing.add_zero R x)⁻¹ ·
      ap (CommutativeRing.add R x) (RealDistance.definite _ p)⁻¹ · @Order.cancel R x y)%_eq.
Defined.

(** This is one fixed real line. Keep the universes of the norm
    calculation internal when using it as an instance of [Metric]. *)
Monomorphic Definition real_metric := scalar_metric.
(** @math [8.4.20] Apply that absolute value to the difference. *)
Definition real_distance := Metric.distance real_metric.
