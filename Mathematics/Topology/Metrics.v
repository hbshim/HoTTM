(** * Pseudometrics, metrics and open balls *)
From HoTTM.Mathematics.Topology Require Export Completeness.
From HoTTM.Mathematics.Analysis Require Export RealOrder.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.
Local Open Scope subset_scope.
Local Opaque RationalScale.line.
Local Notation R := Dedekind.Real.Real.
Local Notation O := (CommutativeRing.zero RealRing.ring).
Local Notation P := RealOrder.cone.
Local Notation L := RealOrder.linear.
Declare Scope metric_scope.
Delimit Scope metric_scope with metric.
Notation "x < y" := (Order.lt RealOrder.cone x y) : metric_scope.
Notation "x ≤ y" := (Order.le RealOrder.cone x y) : metric_scope.
Notation "x + y" := (CommutativeRing.add RealRing.ring x y) : metric_scope.
Local Open Scope metric_scope.

(** Positive radii form a subtype. We use real radii for the statements
    and rational witnesses for simultaneous refinement. *)
Definition Radius := ∑ r : R, O < r.
Definition unit_radius : Radius :=
  (CommutativeRing.one RealRing.ring,(Order.lt_zero P _).2 (PositiveCone.contains_one P)).

Definition remaining_radius {x y : R} (p : x < y) : Radius :=
  (@Order.difference RealRing.ring y x,(Order.lt_zero P _).2 p).

Definition within_remaining {x y : R} (p : x < y) {z : R}
  (q : z < (remaining_radius p).1) : x + z < y :=
  transport (λ t ↦ HProp.carrier (x + z < t)) (@Order.cancel RealRing.ring x y)
    (Order.translate P x _ _ q).

(** Pull out one rational point of the open interval. *)
Definition intermediate_radius (r : Radius) :
  exists_merely (λ a : Radius ↦ a.1 < r.1).
Proof.
  pose (p := transport HProp.carrier (RealOrder.strict O r.1) r.2).
  refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [q [h u]].
  pose (a := Dedekind.rational q).
  apply ptr. refine '(@Sig.pair _ _ (a,_) _).
  - exact (transport HProp.carrier (RealOrder.strict O a)⁻¹%_eq (Locators.from_upper O q h)).
  - exact (transport HProp.carrier (RealOrder.strict a r.1)⁻¹%_eq (Locators.from_lower r.1 q u)).
Defined.

Definition common_radius (r s : Radius) :
  exists_merely (λ t : Radius ↦ (t.1 < r.1) × (t.1 < s.1)).
Proof.
  pose (p := transport HProp.carrier (RealOrder.strict O r.1) r.2).
  pose (q := transport HProp.carrier (RealOrder.strict O s.1) s.2).
  refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [a [h u]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [b [k v]].
  assert (both : ∑ c, Dedekind.upper O c × (Dedekind.Real.lower r.1 c × Dedekind.Real.lower s.1 c)).
  { elim (RationalScale.decide_lt a b) using Sum.Sum_rect.
    - intro l. exact (a,(h,(u,Dedekind.Real.down s.1 a b l v))).
    - intro l. exact (b,(k,(CutAddition.lower_le r.1 l u,v))). }
  pose (w := Dedekind.rational both.1).
  apply ptr. refine '(@Sig.pair _ _ (w,_) _).
  - exact (transport HProp.carrier (RealOrder.strict O w)⁻¹%_eq (Locators.from_upper O _ both.2.1)).
  - refine '(_, _).
    + exact (transport HProp.carrier (RealOrder.strict w r.1)⁻¹%_eq
        (Locators.from_lower r.1 _ both.2.2.1)).
    + exact (transport HProp.carrier (RealOrder.strict w s.1)⁻¹%_eq
        (Locators.from_lower s.1 _ both.2.2.2)).
Defined.

Definition radius_for_two_steps (r : Radius) :
  exists_merely (λ t : Radius ↦ ∏ a b : R, a < t.1 → b < t.1 → a + b < r.1).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (intermediate_radius r)). intros [u p].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (common_radius u (remaining_radius p))).
  intros [t [e f]]. apply ptr. refine '(@Sig.pair _ _ t _). intros a b h k.
  refine '(Order.transitive P (y := u.1 + b) _ (within_remaining p (Order.transitive P k f))).
  rewrite (CommutativeRing.add_comm RealRing.ring a b). rewrite (CommutativeRing.add_comm RealRing.ring u.1 b).
  exact (Order.translate P b _ _ (Order.transitive P h e)).
Defined.

(** Use the fixed ring operations, so equality of the two sums in a
    triangle does not require expanding the construction of the reals. *)
Local Opaque Order.lt RealRing.mul CutAddition.neg CutAddition.add.
Local Unset Polymorphic Inductive Cumulativity.
(** @math [8.1.10] Distinct points can have distance zero. *)
Prod Inductive Pseudometric (X : Type) :=
  distance : X → X → R;
  nonnegative : ∏ x y, O ≤ distance x y;
  diagonal : ∏ x, distance x x = O;
  symmetric : ∏ x y, distance x y = distance y x;
  triangle : ∏ x y z, distance x z ≤ distance x y + distance y z.
Export Pseudometric (Pseudometric(..)).
Arguments Pseudometric.distance {X} _ _ _.
Arguments Pseudometric.nonnegative {X} _ _ _.
Arguments Pseudometric.diagonal {X} _ _.
Arguments Pseudometric.symmetric {X} _ _ _.
Arguments Pseudometric.triangle {X} _ _ _ _.
Notation distance := Pseudometric.distance (only parsing).

(** @math [8.1.20] A pseudometric in which zero distance implies equality. *)
Prod Inductive Metric (X : Type) :=
  pseudometric ( distance; nonnegative; diagonal; symmetric; triangle ) :> Pseudometric X;
  separated : ∏ x y, distance x y = O → x = y.
Export Metric (Metric(..)).
Export (coercions) Metric.
Arguments Metric.separated {X} _ _ _ _.

Section Balls.
  Context {X : Type} (d : Pseudometric X).

  Definition metric_relation (r : Radius) : Subset (X × X) :=
    λ p ↦ distance d p.1 p.2 < r.1.
  Definition metric_ball (x : X) (r : Radius) : Subset X := ball (metric_relation r) x.

  Definition ball_center (x : X) (r : Radius) : metric_ball x r x :=
    transport (λ y ↦ HProp.carrier (y < r.1)) (Pseudometric.diagonal d x)⁻¹%_eq r.2.

  Definition ball_symmetry {r : Radius} {x y : X} (p : metric_ball x r y) : metric_ball y r x :=
    transport (λ z ↦ HProp.carrier (z < r.1)) (Pseudometric.symmetric d x y) p.

  Definition ball_inside {x y : X} {r : Radius} (p : metric_ball x r y) :
    metric_ball y (remaining_radius p) ⊆ metric_ball x r :=
    λ z h ↦ Order.mixed P L (Pseudometric.triangle d x y z) (within_remaining p h).
End Balls.

Section MetricTopology.
  Context {X : Type} (d : Pseudometric X).

  Definition contains_ball (x : X) (U : Subset X) :=
    exists_merely (λ r ↦ metric_ball d x r ⊆ U).

  Local Definition contains_full (x : X) : contains_ball x full.
  Proof. apply ptr. refine '(@Sig.pair _ _ unit_radius _). exact (λ _ _ ↦ One.pt). Defined.

  Local Definition contains_larger (x : X) (U V : Subset X) (s : U ⊆ V) :
    contains_ball x U → contains_ball x V.
  Proof.
    intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [r a].
    apply ptr. refine '(@Sig.pair _ _ r _). exact (λ y b ↦ s y (a y b)).
  Defined.

  Local Definition contains_meet (x : X) (U V : Subset X) :
    contains_ball x U → contains_ball x V → contains_ball x (U ∩ V).
  Proof.
    intros m n. refine '(PropTrunc_rec prop_trunc_is_prop _ m). intros [r a].
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [s b].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (common_radius r s)). intros [t [i j]].
    apply ptr. refine '(@Sig.pair _ _ t _). intros y p.
    exact (a y (Order.transitive P p i),b y (Order.transitive P p j)).
  Defined.

  Definition metric_topology :=
    topology_of_neighborhoods contains_ball contains_full contains_larger contains_meet.

  Definition metric_open (U : Subset X) :
    is_open metric_topology U ↔ (∏ x, U x → contains_ball x U) := (id _,id _).

  (** @math [8.1.30] Leave enough radius for a ball around each interior point. *)
  Definition metric_ball_open (x : X) (r : Radius) : is_open metric_topology (metric_ball d x r).
  Proof.
    intros y p. apply ptr. exact (@Sig.pair _ _ (remaining_radius p) (ball_inside d p)).
  Defined.

  Definition metric_neighborhood (x : X) (U : Subset X) :
    neighborhood metric_topology x U ↔ contains_ball x U.
  Proof.
    refine '(_, _).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
      exact (contains_larger x V U s (v x a)).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [r s].
      exact (local_intro (metric_ball_open x r) (ball_center d x r) s).
  Defined.

  Definition metric_ball_base (x : X) : is_neighborhood_base metric_topology x (metric_ball d x).
  Proof.
    refine '(ball_center d x,_). intro U. refine '(_, _).
    - intro v. refine '(PropTrunc_rec prop_trunc_is_prop _ ((metric_neighborhood x U).1 v)).
      intros [r s]. exact (basic_intro _ r (ball_center d x r) s).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [r [a s]].
      exact (local_intro (metric_ball_open x r) a s).
  Defined.
End MetricTopology.

(** The uniformity has one basic relation for each positive tolerance.
    Keep this presentation independent of the neighborhood construction. *)
Section MetricUniformity.
  Context {X : Type} (d : Pseudometric X).

  Definition metric_uniformity : Uniformity X.
  Proof.
    refine 'Uniformity.literal {|
      entourage := λ E ↦ exists_merely (λ r ↦ metric_relation d r ⊆ E);
      whole := _; upward := _; inter := _; diagonal := _; inverse := _; square := _ |}.
    - apply ptr. refine '(@Sig.pair _ _ unit_radius _). exact (λ _ _ ↦ One.pt).
    - intros E F s e. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r a].
      apply ptr. refine '(@Sig.pair _ _ r _). exact (λ p b ↦ s p (a p b)).
    - intros E F e f. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r a].
      refine '(PropTrunc_rec prop_trunc_is_prop _ f). intros [s b].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (common_radius r s)). intros [t [i j]].
      apply ptr. refine '(@Sig.pair _ _ t _). intros p w.
      exact (a p (Order.transitive P w i),b p (Order.transitive P w j)).
    - intros E e x. refine '(PropTrunc_rec (HProp.witness (E (x,x))) _ e). intros [r a].
      exact (a (x,x) (ball_center d x r)).
    - intros E e. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r a].
      apply ptr. refine '(@Sig.pair _ _ r _). intros [x y] w. exact (a (y,x) (ball_symmetry d w)).
    - intros E e. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r a].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (radius_for_two_steps r)). intros [t k].
      apply ptr. refine '(@Sig.pair _ _ (metric_relation d t) _). refine '(_, _).
      + apply ptr. exact (@Sig.pair _ _ t (subset_refl _)).
      + intros x y z b c. apply (a (x,z)).
        exact (Order.mixed P L (Pseudometric.triangle d x y z) (k _ _ b c)).
  Defined.

  Definition metric_entourage (r : Radius) : entourage metric_uniformity (metric_relation d r).
  Proof. apply ptr. exact (@Sig.pair _ _ r (subset_refl _)). Defined.

  (** @math [8.1.40] Entourages of small distance give the same topology as balls. *)
  Definition metric_uniform_topology : metric_topology d = uniform_topology metric_uniformity.
  Proof.
    apply topology_ext.
    - intros U o x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (o x a)). intros [r s].
      exact (basic_intro (balls metric_uniformity x) (metric_relation d r,metric_entourage r)
        (ball_center d x r) s).
    - intros U o x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (o x a)). intros [[E e] [b s]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r t].
      apply ptr. refine '(@Sig.pair _ _ r _). exact (λ y w ↦ s y (t (x,y) w)).
  Defined.
End MetricUniformity.

Definition is_metrizable {X} (T : Topology X) :=
  exists_merely (λ d : Metric X ↦ metric_topology d = T).

Definition metric_separated {X} (d : Metric X) : uniform_separated (metric_uniformity d).
Proof.
  intros x y h. apply (Metric.separated d).
  refine '(Order.antisymmetric P L _ (Pseudometric.nonnegative d x y)).
  intro p. pose (r := ((distance d x y,p) : Radius)).
  exact (Order.irreflexive P _ (h _ (metric_entourage d r))).
Defined.

(** Vanishing distance is a reflexive proposition refining equality.
    Separation therefore supplies sethood even when the original type
    was given without a truncation hypothesis. *)
Definition metric_carrier_set {X} (d : Metric X) : is_set X :=
  @set_of_reflexive_prop_relation X (λ x y ↦ distance d x y = O)
    (Pseudometric.diagonal d) (λ x y ↦ Dedekind.carrier_set _ _) (Metric.separated d).

Definition metric_hausdorff {X} (d : Metric X) : hausdorff (metric_topology d) :=
  transport hausdorff (metric_uniform_topology d)⁻¹%_eq
    ((uniform_hausdorff (metric_uniformity d) (metric_carrier_set d)).1 (metric_separated d)).

Prod Inductive MetricSpace :=
  carrier : Type;
  metric : Metric carrier.
Export MetricSpace (MetricSpace(..)).

Definition underlying_space (X : MetricSpace) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := MetricSpace.carrier X;
    carrier_set := metric_carrier_set (MetricSpace.metric X);
    topology := metric_topology (MetricSpace.metric X) |}.
