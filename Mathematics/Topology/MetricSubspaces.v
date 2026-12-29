(** * Induced metrics and the discrete metric *)
From HoTTM.Mathematics.Topology Require Export MetricConvergence.
Local Open Scope subset_scope.
Local Open Scope metric_scope.
Local Opaque RationalScale.line Order.lt RealRing.mul CutAddition.neg CutAddition.add.
Local Opaque metric_topology.
Local Notation R := RealRing.ring.
Local Notation O := (CommutativeRing.zero R).
Local Notation I := (CommutativeRing.one R).
Local Notation P := RealOrder.cone.

Section Restriction.
  Context {X : Type} (d : Metric X) (A : Subset X).
  Local Notation Z := (∑ x, A x).
  Let inc : Z → X := Sig.pr1.

  Definition subspace_metric : Metric Z.
  Proof.
    refine 'Metric.literal {|
      distance := λ x y ↦ distance d (inc x) (inc y);
      nonnegative := λ x y ↦ Metric.nonnegative d (inc x) (inc y);
      diagonal := λ x ↦ Metric.diagonal d (inc x);
      symmetric := λ x y ↦ Metric.symmetric d (inc x) (inc y);
      triangle := λ x y z ↦ Metric.triangle d (inc x) (inc y) (inc z);
      separated := _ |}.
    intros x y p.
    exact (subtype_eq (λ z ↦ HProp.witness (A z)) (Metric.separated d _ _ p)).
  Defined.

  Definition subspace_isometry : isometry subspace_metric d inc := λ x y ↦ refl _.

  (** Both topologies have exactly the same family of balls as a local base. *)
  Definition metric_subspace :
    metric_topology subspace_metric = subspace (metric_topology d) A.
  Proof.
    apply topology_eq_of_neighborhoods. intros x U.
    pose (a := (metric_ball_base subspace_metric x).2 U).
    pose (b := (relative_neighborhood_base (metric_topology d) A x
      (metric_ball_base d (inc x))).2 U).
    exact (b.2 ∘ a.1,a.2 ∘ b.1).
  Defined.

  (** @math [8.3.70] Closed subspaces inherit sequential completeness. *)
  Definition closed_metric_complete (c : metric_complete d)
    (a : closed (metric_topology d) A) : metric_complete subspace_metric.
  Proof.
    intros p k.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (c (inc ∘ p) k)). intros [x u].
    assert (h : A x).
    { apply (closure_least (metric_topology d) a (subset_refl A) x).
      apply (sequential_below_closure (metric_topology d) A x).
      apply ptr. refine '(@Sig.pair _ _ (inc ∘ p) _).
      exact ((λ n ↦ (p n).2),(metric_sequence_limit d _ _).2 u). }
    apply ptr. exact (@Sig.pair _ _ (x,h) u).
  Defined.
End Restriction.

(** The test for equality is input data. On a decidable type the distance
    reduces with this test even before we use any theorem about the reals. *)
Section Discrete.
  Context {X : Type} (dec : equality_decision X).

  Definition discrete_distance (x y : X) := choose_if (dec x y) O I.

  Local Definition same (x : X) : discrete_distance x x = O :=
    choose_yes (dec x x) (refl x) O I.

  Local Definition different {x y : X} (n : x = y → Zero) : discrete_distance x y = I :=
    choose_no (dec x y) n O I.

  Local Definition unit_test (x y : X) : discrete_distance x y < I → x = y.
  Proof.
    intro h. elim (dec x y) using Sum.Sum_rect.
    - exact (id _).
    - intro n. rewrite (different n) in h. exact (disprove (Order.irreflexive P _ h)).
  Defined.

  Definition discrete_metric : Metric X.
  Proof.
    refine 'Metric.literal {| distance := discrete_distance; nonnegative := _;
      diagonal := same; symmetric := _; triangle := _; separated := _ |}.
    - intros x y. elim (dec x y) using Sum.Sum_rect.
      + intro p. rewrite p. rewrite (same y). exact (Order.irreflexive P O).
      + intro n. rewrite (different n). exact (Order.weak P unit_radius.2).
    - intros x y. elim (dec x y) using Sum.Sum_rect.
      + intro p. rewrite p. exact (refl _).
      + intro n. exact (different n · (different (λ p ↦ n (p⁻¹)%_eq))⁻¹)%_eq.
    - intros x y z. elim (dec x y) using Sum.Sum_rect.
      + intro p. rewrite p. rewrite (same y). rewrite (CommutativeRing.add_comm R O _).
        rewrite (CommutativeRing.add_zero R _). exact (Order.irreflexive P _).
      + intro n. rewrite (different n). elim (dec y z) using Sum.Sum_rect.
        * intro p. rewrite p. rewrite (same z). rewrite (CommutativeRing.add_zero R _).
          rewrite (different (λ q ↦ n (q · p⁻¹)%_eq)). exact (Order.irreflexive P _).
        * intro m. rewrite (different m).
          assert (u : I < I + I).
          { pose (w := Order.translate P I O I unit_radius.2).
            rewrite (CommutativeRing.add_zero R I) in w. exact w. }
          elim (dec x z) using Sum.Sum_rect.
          -- intro p. rewrite p. rewrite (same z). exact (Order.weak P (Order.transitive P unit_radius.2 u)).
          -- intro k. rewrite (different k). exact (Order.weak P u).
    - intros x y p. apply (unit_test x y). rewrite p. exact unit_radius.2.
  Defined.

  Definition discrete_metric_topology : metric_topology discrete_metric = discrete X.
  Proof.
    apply topology_ext.
    - exact (λ _ _ ↦ One.pt).
    - intros U _. apply ((metric_open discrete_metric U).2). intros x a.
      apply ptr. refine '(@Sig.pair _ _ unit_radius _). intros y h.
      exact (transport (λ z ↦ HProp.carrier (U z)) (unit_test x y h) a).
  Defined.

  (** A tail of diameter less than one is constant. This works for nets. *)
  Definition discrete_metric_complete : complete (metric_uniformity discrete_metric).
  Proof.
    apply ((metric_complete_nets discrete_metric).2). intros J D p k.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (k unit_radius)). intros [i b].
    apply ptr. refine '(@Sig.pair _ _ (p i) _). intro r. apply ptr. refine '(@Sig.pair _ _ i _).
    intros j h. rewrite (unit_test _ _ (b i j (Direction.reflexive D i) h))⁻¹%_eq.
    exact (ball_center discrete_metric (p i) r).
  Defined.
End Discrete.
