(** * Continuity, convergence and completeness in terms of distances *)
From HoTTM.Mathematics.Topology Require Export Metrics SpaceIdentity.
Local Open Scope subset_scope.
Local Open Scope metric_scope.
Local Opaque RationalScale.line Order.lt RealRing.mul CutAddition.neg CutAddition.add.
Local Notation P := RealOrder.cone.
Local Notation L := RealOrder.linear.
Local Opaque metric_topology.

Section Continuity.
  Context {X Y : Type} (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y).

  Local Notation T := (metric_topology d).
  Local Notation S := (metric_topology e).

  Definition controls_at (x : X) (ε δ : Radius) :=
    metric_ball d x δ ⊆ preimage f (metric_ball e (f x) ε).

  Definition metric_continuous_at (x : X) :=
    ∏ ε, exists_merely (controls_at x ε).

  Definition metric_continuity_at (x : X) : continuous_at T S f x ↔ metric_continuous_at x.
  Proof.
    refine '(_, _).
    - intros c ε. apply ((metric_neighborhood d x (preimage f (metric_ball e (f x) ε))).1).
      apply (c (metric_ball e (f x) ε)).
      exact (open_neighborhood S (metric_ball_open e (f x) ε) (ball_center e (f x) ε)).
    - intros c V v. refine '(PropTrunc_rec prop_trunc_is_prop _ ((metric_neighborhood e _ _).1 v)).
      intros [ε s]. refine '(PropTrunc_rec prop_trunc_is_prop _ (c ε)). intros [δ t].
      exact (local_intro (metric_ball_open d x δ) (ball_center d x δ) (λ y b ↦ s (f y) (t y b))).
  Defined.

  (** @math [8.2.10] The pointwise $\varepsilon,\delta$ condition is topological continuity. *)
  Definition metric_continuity : continuous T S f ↔ (∏ x, metric_continuous_at x) :=
    (λ c x ↦ (metric_continuity_at x).1 ((continuity_at_points T S f).1 c x),
     λ c ↦ (continuity_at_points T S f).2 (λ x ↦ (metric_continuity_at x).2 (c x))).

  Definition metric_uniformly_continuous :=
    ∏ ε, exists_merely (λ δ ↦ ∏ x, controls_at x ε δ).

  Definition metric_uniform_continuity :
    uniformly_continuous (metric_uniformity d) (metric_uniformity e) f ↔ metric_uniformly_continuous.
  Proof.
    refine '(_, _).
    - intros u ε. refine '(PropTrunc_rec prop_trunc_is_prop _ (u _ (metric_entourage e ε))).
      intros [δ t]. apply ptr. refine '(@Sig.pair _ _ δ _). exact (λ x y ↦ t (x,y)).
    - intros u E v. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [ε s].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (u ε)). intros [δ t].
      apply ptr. refine '(@Sig.pair _ _ δ _). intros [x y] a. exact (s (f x,f y) (t x y a)).
  Defined.

  (** A supplied modulus gives a radius without eliminating a truncation. *)
  Definition modulus_at (x : X) := ∑ m : Radius → Radius, ∏ ε, controls_at x ε (m ε).
  (** @math [8.2.20] Choose an input radius for every output radius, uniformly in the point. *)
  Definition uniform_modulus := ∑ m : Radius → Radius, ∏ ε x, controls_at x ε (m ε).

  Definition continuous_with_modulus (m : ∏ x, modulus_at x) : continuous T S f.
  Proof.
    apply metric_continuity. intros x ε. apply ptr.
    exact (@Sig.pair _ _ ((m x).1 ε) ((m x).2 ε)).
  Defined.

  Definition specialize_modulus (m : uniform_modulus) (x : X) : modulus_at x :=
    @Sig.pair _ (λ n : Radius → Radius ↦ ∏ ε, controls_at x ε (n ε)) m.1 (λ ε ↦ m.2 ε x).

  Definition uniform_with_modulus (m : uniform_modulus) :
    uniformly_continuous (metric_uniformity d) (metric_uniformity e) f.
  Proof.
    apply metric_uniform_continuity. intro ε. apply ptr. exact (@Sig.pair _ _ (m.1 ε) (m.2 ε)).
  Defined.
End Continuity.

Section Composition.
  Context {X Y Z : Type} {d : Pseudometric X} {e : Pseudometric Y} {h : Pseudometric Z}
    {f : X → Y} {g : Y → Z}.

  (** @math [8.2.30] For a composite, feed the tolerance through the second modulus and then the first. *)
  Definition compose_moduli (a : uniform_modulus d e f) (b : uniform_modulus e h g) :
    uniform_modulus d h (g ∘ f).
  Proof.
    refine '(@Sig.pair _ _ (a.1 ∘ b.1) _).
    exact (λ ε x y w ↦ b.2 ε (f x) (f y) (a.2 (b.1 ε) x y w)).
  Defined.
End Composition.

Section Convergence.
  Context {X : Type} (d : Pseudometric X).

  Definition metric_filter_limit (F : Filter X) (x : X) :
    filter_limit (metric_topology d) F x ↔ (∏ r, belongs F (metric_ball d x r)).
  Proof.
    refine '(_, _).
    - intros l r. exact (l _ (local_base_member (metric_ball_base d x) r)).
    - intros l U u.
      refine '(PropTrunc_rec (HProp.witness (belongs F U)) _ ((metric_neighborhood d x U).1 u)).
      intros [r s]. exact (Filter.upward F s (l r)).
  Defined.

  Definition metric_limit {J} (I : Direction J) (p : J → X) (x : X) :=
    ∏ r, eventually I p (metric_ball d x r).

  Definition metric_net_limit {J} (I : Direction J) (p : J → X) (x : X) :
    net_limit (metric_topology d) I p x ↔ metric_limit I p x := metric_filter_limit (tail_filter I p) x.

  Definition metric_sequence_limit (p : ℕ → X) (x : X) :
    sequence_limit (metric_topology d) p x ↔ metric_limit sequence_direction p x :=
    metric_net_limit sequence_direction p x.

  Definition metric_cauchy {J} (I : Direction J) (p : J → X) :=
    ∏ r : Radius, exists_merely (λ i ↦ ∏ j k, later I i j → later I i k →
      distance d (p j) (p k) < r.1).

  Definition metric_cauchy_iff {J} (I : Direction J) (p : J → X) :
    cauchy_net (metric_uniformity d) I p ↔ metric_cauchy I p.
  Proof.
    refine '(_, _).
    - intros c r. refine '(PropTrunc_rec prop_trunc_is_prop _ (c _ (metric_entourage d r))).
      intros [A [a s]]. refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [i b].
      apply ptr. refine '(@Sig.pair _ _ i _). exact (λ j k u v ↦ s _ _ (b j u) (b k v)).
    - intros c E e. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [r s].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (radius_for_two_steps r)). intros [t w].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (c t)). intros [i a].
      apply ptr. refine '(@Sig.pair _ _ (metric_ball d (p i) t) _). refine '(_, _).
      + apply ptr. refine '(@Sig.pair _ _ i _). exact (λ j ↦ a i j (Direction.reflexive I i)).
      + intros x y b v. apply (s (x,y)).
        exact (Order.mixed P L (Pseudometric.triangle d x (p i) y) (w _ _ (ball_symmetry d b) v)).
  Defined.

  (** @math [8.3.10] Every Cauchy sequence has a limit, expressed by mere existence. *)
  Definition metric_complete :=
    ∏ p : ℕ → X, metric_cauchy sequence_direction p → exists_merely (metric_limit sequence_direction p).

  (** @math [8.3.30] Filter completeness implies sequential completeness via nets indexed by the naturals. *)
  Definition complete_metric_sequences (c : complete (metric_uniformity d)) : metric_complete.
  Proof.
    intros p a. pose (k := (metric_cauchy_iff sequence_direction p).2 a).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (c _ k)). intros [x u].
    apply ptr. refine '(@Sig.pair _ _ x _). apply ((metric_sequence_limit p x).1).
    exact (transport (λ S ↦ sequence_limit S p x) (metric_uniform_topology d)⁻¹%_eq u).
  Defined.
End Convergence.

(** The converse for arbitrary nets uses the canonical net of a filter.
    There is no selection of a point from each member. *)
(** @math [8.3.20] Uniform filter completeness is equivalent to convergence of all Cauchy nets. *)
Definition metric_complete_nets {X} (d : Pseudometric X) :
  complete (metric_uniformity d) ↔
    (∏ J (I : Direction J) (p : J → X), metric_cauchy d I p → exists_merely (metric_limit d I p)).
Proof.
  refine '(_, _).
  - intros c J I p a. refine '(PropTrunc_rec prop_trunc_is_prop _ (c _ ((metric_cauchy_iff d I p).2 a))).
    intros [x u]. apply ptr. refine '(@Sig.pair _ _ x _). apply ((metric_net_limit d I p x).1).
    exact (transport (λ T ↦ net_limit T I p x) (metric_uniform_topology d)⁻¹%_eq u).
  - intros c F a.
    assert (b : cauchy_net (metric_uniformity d) (sample_direction F) (sampled F)).
    { intros E e. refine '(PropTrunc_rec prop_trunc_is_prop _ (a E e)). intros [A [s t]].
      apply ptr. exact (@Sig.pair _ _ A ((sampled_eventually F A).1 s,t)). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (c _ _ _ ((metric_cauchy_iff d _ _).1 b))).
    intros [x u]. apply ptr. refine '(@Sig.pair _ _ x _).
    apply ((sampled_limit F _ x).2).
    exact (transport (λ T ↦ net_limit T (sample_direction F) (sampled F) x)
      (metric_uniform_topology d) ((metric_net_limit d _ _ x).2 u)).
Defined.

(** A rate gives an actual index. A convergence proof only promises a
    sufficiently late index for each tolerance. *)
(** @math [8.2.40] Keep a tail threshold for each requested accuracy. *)
Definition metric_rate {X} (d : Pseudometric X) (p : ℕ → X) (x : X) :=
  ∑ N : Radius → ℕ, ∏ r n, nat_le (N r) n → distance d x (p n) < r.1.

Definition sequence_limit_with_rate {X} {d : Pseudometric X} {p : ℕ → X} {x : X}
  (a : metric_rate d p x) : sequence_limit (metric_topology d) p x.
Proof.
  apply ((metric_sequence_limit d p x).2). intro r. apply ptr.
  refine '(@Sig.pair _ _ (a.1 r) _). intros n h.
  exact (PropTrunc_rec (HProp.witness (metric_ball d x r (p n))) (a.2 r n) h).
Defined.

Definition map_metric_rate {X Y} {d : Pseudometric X} {e : Pseudometric Y}
  {f : X → Y} {p : ℕ → X} {x : X} (m : modulus_at d e f x) (a : metric_rate d p x) :
  metric_rate e (f ∘ p) (f x).
Proof.
  refine '(@Sig.pair _ _ (a.1 ∘ m.1) _).
  exact (λ r n h ↦ m.2 r (p n) (a.2 (m.1 r) n h)).
Defined.

Definition identity_modulus {X} (d : Pseudometric X) : uniform_modulus d d (id X) :=
  (id Radius,λ _ _ ↦ subset_refl _).

Definition isometry {X Y} (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y) :=
  ∏ x y, distance e (f x) (f y) = distance d x y.

Definition isometry_modulus {X Y} {d : Pseudometric X} {e : Pseudometric Y}
  {f : X → Y} (h : isometry d e f) : uniform_modulus d e f.
Proof.
  refine '(@Sig.pair _ _ (id Radius) _). intros r x y a.
  exact (transport (λ z ↦ HProp.carrier (z < r.1)) (h x y)⁻¹%_eq a).
Defined.

Definition isometry_continuous {X Y} {d : Pseudometric X} {e : Pseudometric Y}
  {f : X → Y} (h : isometry d e f) : continuous (metric_topology d) (metric_topology e) f :=
  continuous_with_modulus d e f (specialize_modulus d e f (isometry_modulus h)).

(** @math [8.2.50] A distance-preserving equivalence of pseudometric spaces is a homeomorphism. *)
Definition isometry_homeomorphism {X Y} {d : Pseudometric X} {e : Pseudometric Y}
  (f : X ≃ Y) (h : isometry d e f) : Homeomorphism (metric_topology d) (metric_topology e).
Proof.
  refine 'Homeomorphism.literal {| homeo_equiv := f; homeo_continuous := isometry_continuous h;
    homeo_inverse_continuous := _ |}.
  apply isometry_continuous. intros x y.
  refine '((h _ _)⁻¹ · _)%_eq.
  rewrite (Equiv.counit f x). rewrite (Equiv.counit f y). exact (refl _).
Defined.

(** @math [8.2.60] An isometric equivalence identifies the bundled metric spaces. *)
Definition isometry_space_eq (X Y : MetricSpace)
  (f : MetricSpace.carrier X ≃ MetricSpace.carrier Y)
  (h : isometry (MetricSpace.metric X) (MetricSpace.metric Y) f) :
  underlying_space X = underlying_space Y :=
  @homeomorphism_space_eq (underlying_space X) (underlying_space Y) (isometry_homeomorphism f h).
