(** * Cauchy filters, nets and total boundedness *)
From HoTTM.Mathematics.Topology Require Export UniformBases.
Local Open Scope subset_scope.

Definition small_diameter {X} (E : Subset (X × X)) (A : Subset X) :=
  ∏ x y, A x → A y → E (x,y).
Definition cauchy {X} (D : Uniformity X) (F : Filter X) :=
  ∏ E, entourage D E → exists_merely (λ A ↦ belongs F A × small_diameter E A).
Definition cauchy_net {X J} (D : Uniformity X) (L : Direction J) (p : J → X) :=
  cauchy D (tail_filter L p).
Definition complete {X} (D : Uniformity X) :=
  ∏ F, cauchy D F → exists_merely (λ x ↦ filter_limit (uniform_topology D) F x).
(** @math [7.5.60] At each entourage scale finitely many balls cover the space. *)
Definition totally_bounded {X} (D : Uniformity X) :=
  ∏ E, entourage D E → finite_subcover full (ball E).

Definition uniform_filter_limit {X} (D : Uniformity X) (F : Filter X) (x : X) :
  filter_limit (uniform_topology D) F x ↔ (∏ E, entourage D E → belongs F (ball E x)).
Proof.
  refine '(_, _).
  - intros h E e. exact (h _ (ball_neighborhood D e x)).
  - intros h U n. refine '(PropTrunc_rec (HProp.witness (belongs F U)) _ n). intros [V [v [a s]]].
    refine '(PropTrunc_rec (HProp.witness (belongs F U)) _ (v x a)). intros [[E e] [b t]].
    exact (Filter.upward F (U := ball E x) (λ y w ↦ s y (t y w)) (h E e)).
Defined.

Definition uniform_net_limit {X J} (D : Uniformity X) (L : Direction J) (p : J → X) (x : X) :
  net_limit (uniform_topology D) L p x ↔ (∏ E, entourage D E → eventually L p (ball E x)) :=
  uniform_filter_limit D (tail_filter L p) x.

Definition convergent_cauchy {X} {D : Uniformity X} {F : Filter X} {x}
  (l : filter_limit (uniform_topology D) F x) : cauchy D F.
Proof.
  intros E e. refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square e)). intros [G [g [r t]]].
  apply ptr. refine '(@Sig.pair _ _ (ball G x) _). refine '(l _ (ball_neighborhood D g x),_).
  intros y z a b. exact (r y x z (t x y a) b).
Defined.

Definition cauchy_cluster_limit {X} {D : Uniformity X} {F : Filter X}
  (c : cauchy D F) {x} (h : filter_cluster (uniform_topology D) F x) :
  filter_limit (uniform_topology D) F x.
Proof.
  apply ((uniform_filter_limit D F x).2). intros E e. pose (P := belongs F (ball E x)).
  refine '(PropTrunc_rec (HProp.witness P) _ (Uniformity.square D e)). intros [G [g r]].
  refine '(PropTrunc_rec (HProp.witness P) _ (c G g)). intros [A [a t]].
  refine '(PropTrunc_rec (HProp.witness P) _ (h _ (ball_neighborhood D g x) A a)). intros [y [b w]].
  exact (Filter.upward F (V := ball E x) (λ z u ↦ r x y z b (t y z w u)) a).
Defined.

(** @math [7.5.30] Compactness gives every Cauchy filter a limit. *)
Definition compact_complete {X} {D : Uniformity X} (k : compact_space (uniform_topology D)) : complete D.
Proof.
  intros F c. refine '(PropTrunc_rec prop_trunc_is_prop _ (compact_filter k F)). intros [x h].
  apply ptr. exact (@Sig.pair _ _ x (cauchy_cluster_limit c h)).
Defined.

(** @math [7.5.70] Compactness gives finite ball covers at every scale. *)
Definition compact_totally_bounded {X} {D : Uniformity X} (k : compact_space (uniform_topology D)) :
  totally_bounded D.
Proof.
  intros E e. pose (T := uniform_topology D).
  pose (I := ∑ x, ∑ U, is_open T U × (U ⊆ ball E x)).
  pose (B := λ i : I ↦ i.2.1).
  assert (c : covers full B).
  { intros x _. refine '(PropTrunc_rec prop_trunc_is_prop _ (ball_neighborhood D e x)).
    intros [U [u [a s]]]. apply ptr. exact (@Sig.pair _ _ (x,(U,(u,s))) a). }
  refine '(finite_refinement_cover _ (k I B (λ i ↦ i.2.2.1) c)).
  intro i. apply ptr. exact (@Sig.pair _ _ i.1 i.2.2.2).
Defined.

Definition ultra_finite {X J} {F : Filter X} (u : ultrafilter F) (B : J → Subset X)
  (m : FiniteMeet J) (a : belongs F (finite_join B m)) : exists_merely (λ j ↦ belongs F (B j)).
Proof.
  revert a. elim m using FiniteMeet_rect.
  - intro e. refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F e)). intros [x b]. exact (initial_to _ b).
  - intros j t. apply ptr. exact (@Sig.pair _ _ j t).
  - intros l p r q t. elim (u (finite_join B l)) using Sum.Sum_rect.
    + exact p.
    + intro n. apply q. refine '(Filter.upward F _ (Filter.inter F t n)). intros x w.
      refine '(PropTrunc_rec (HProp.witness (finite_join B r x)) _ w.1). intros [a|b].
      * exact (initial_to _ (w.2 a)).
      * exact b.
Defined.

(** @math [7.5.80] On a totally bounded space every ultrafilter is Cauchy. *)
Definition totally_bounded_cauchy {X} {D : Uniformity X} (b : totally_bounded D)
  {F : Filter X} (u : ultrafilter F) : cauchy D F.
Proof.
  intros E e. refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square e)). intros [G [g [r t]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (b G g)). intros [m s].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (ultra_finite u (ball G) m
    (Filter.upward F s (Filter.whole F)))). intros [x a].
  apply ptr. refine '(@Sig.pair _ _ (ball G x) _). refine '(a,_). intros y z p q.
  exact (r _ x _ (t _ _ p) q).
Defined.

(** @math [7.5.90] Completeness and total boundedness give compactness assuming ultrafilter refinements. *)
Definition complete_totally_bounded_compact {X} {D : Uniformity X} (c : complete D)
  (b : totally_bounded D) (z : ∏ F : Filter X, exists_merely (λ G ↦ finer F G × ultrafilter G)) :
  compact_space (uniform_topology D) :=
  ultra_to_compact (λ F u ↦ c F (totally_bounded_cauchy b u)) z.

Definition uniform_cauchy_map {X Y} {D : Uniformity X} {E : Uniformity Y} {f : X → Y}
  (c : uniformly_continuous D E f) {F : Filter X} (h : cauchy D F) : cauchy E (map_filter f F).
Proof.
  (** The image of a small-diameter set can have large membership.
      A ball around the image of one of its points is a small witness. *)
  intros V v. refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square v)).
  intros [G [g [r t]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ (c G g))). intros [A [a d]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F a)). intros [x b].
  apply ptr. refine '(@Sig.pair _ _ (ball G (f x)) _). refine '(_, _).
  - exact (Filter.upward F (V := preimage f (ball G (f x))) (λ y ↦ d x y b) a).
  - intros y z p q. exact (r _ (f x) _ (t _ _ p) q).
Defined.

Definition weak_cauchy {X J} {Y : J → Type} (D : ∏ j, Uniformity (Y j)) (f : ∏ j, X → Y j)
  (F : Filter X) : cauchy (weak_uniformity D f) F ↔ (∏ j, cauchy (D j) (map_filter (f j) F)).
Proof.
  refine '(_, _).
  - intros h j. exact (uniform_cauchy_map (weak_uniform_projections D f j) h).
  - intros h E e. refine '(PropTrunc_rec prop_trunc_is_prop _ e). intros [m s].
    pose (B := uniform_cylinder D f).
    assert (a : exists_merely (λ A ↦ belongs F A × small_diameter (finite_meet B m) A)).
    { clear s. elim m using FiniteMeet_rect.
      - apply ptr. refine '(@Sig.pair _ _ full _). exact (Filter.whole F,λ _ _ _ _ ↦ One.pt).
      - intros [j [V v]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (h j V v)). intros [A [b t]].
        apply ptr. refine '(@Sig.pair _ _ (preimage (f j) A) _).
        exact (b,λ x y ↦ t (f j x) (f j y)).
      - intros i p j q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [U [u r]].
        refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [V [v t]].
        apply ptr. refine '(@Sig.pair _ _ (U ∩ V) _). refine '(Filter.inter F u v,_).
        intros x y l k. exact (r x y l.1 k.1,t x y l.2 k.2). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [U [u t]].
    apply ptr. refine '(@Sig.pair _ _ U _). exact (u,λ x y p q ↦ s _ (t x y p q)).
Defined.

(** @math [7.5.100] A product of complete separated uniform spaces with set carriers is complete. *)
Definition complete_product {J} {Y : J → Type} (D : ∏ j, Uniformity (Y j)) (c : ∏ j, complete (D j))
  (s : ∏ j, is_set (Y j)) (sep : ∏ j, uniform_separated (D j)) :
  complete (product_uniformity D).
Proof.
  intros F h. pose (f := λ j (x : ∏ i, Y i) ↦ x j). pose (S := λ j ↦ uniform_topology (D j)).
  pose (k := (weak_cauchy D f F).1 h).
  pose (r := λ j ↦ hausdorff_limit (s j) ((uniform_hausdorff (D j) (s j)).1 (sep j))
    (map_filter (f j) F) (c j _ (k j))).
  pose (x := λ j ↦ (r j).1). apply ptr. refine '(@Sig.pair _ _ x _).
  exact ((weak_uniform_limit D f F x).2 (λ j ↦ (r j).2)).
Defined.

Definition closed_complete {X} (D : Uniformity X) (c : complete D)
  {A : Subset X} (a : closed (uniform_topology D) A) : complete (subspace_uniformity D A).
Proof.
  intros F k. pose (S := uniform_topology D).
  pose (inc := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))).
  pose (f := λ _ : One ↦ inc). pose (E := λ _ : One ↦ D).
  pose (v := (weak_cauchy E f F).1 k One.pt).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (c _ v)). intros [x l].
  assert (b : A x).
  { apply (closure_of_closed a x). apply ((closure_filter S A x).2).
    apply ptr. refine '(@Sig.pair _ _ (map_filter inc F) _).
    exact (Filter.upward F (V := preimage inc A) (λ z _ ↦ z.2) (Filter.whole F),l). }
  apply ptr. refine '(@Sig.pair _ _ (x,b) _).
  exact ((weak_uniform_limit E f F (x,b)).2 (λ _ ↦ l)).
Defined.
