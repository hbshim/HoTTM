(** * Pointwise and uniform convergence of functions *)
From HoTTM.Mathematics.Topology Require Export Completeness SpaceIdentity.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

(** A family is presented by its evaluation map. Taking I to be a subtype
    gives the induced topology on an arbitrary collection of functions. *)
Definition pointwise_topology {X Y I} (S : Topology Y) (f : I → X → Y) :=
  initial_topology (λ _ : X ↦ S) (λ x i ↦ f i x).
Definition pointwise_uniformity {X Y I} (D : Uniformity Y) (f : I → X → Y) :=
  weak_uniformity (λ _ : X ↦ D) (λ x i ↦ f i x).

Definition pointwise_limit {X Y I J} (S : Topology Y) (f : I → X → Y) (L : Direction J) (p : J → I) (i : I) :
  net_limit (pointwise_topology S f) L p i ↔ (∏ x, net_limit S L (λ j ↦ f (p j) x) (f i x)) :=
  filter_initial_limit (λ _ : X ↦ S) (λ x i ↦ f i x) (tail_filter L p) i.

Definition pointwise_cauchy {X Y I J} (D : Uniformity Y) (f : I → X → Y) (L : Direction J) (p : J → I) :
  cauchy_net (pointwise_uniformity D f) L p ↔ (∏ x, cauchy_net D L (λ j ↦ f (p j) x)) :=
  weak_cauchy (λ _ : X ↦ D) (λ x i ↦ f i x) (tail_filter L p).

Section UniformConvergence.
  Context {X Y I : Type} (D : Uniformity Y) (f : I → X → Y) (A : Subset X).
  Definition close_on (E : Subset (Y × Y)) : Subset (I × I) :=
    λ p ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : A x ↦ E (f p.1 x,f p.2 x))).

  Definition uniform_on : Uniformity I.
  Proof.
    refine 'Uniformity.literal {| entourage := λ V ↦ exists_merely (λ E ↦ entourage D E × (close_on E ⊆ V));
      whole := _; upward := _; inter := _; diagonal := _; inverse := _; square := _ |}.
    - apply ptr. refine '(@Sig.pair _ _ full _). exact (Uniformity.whole D,λ _ _ ↦ One.pt).
    - intros U V s h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [E [e t]].
      apply ptr. refine '(@Sig.pair _ _ E _). exact (e,λ i w ↦ s i (t i w)).
    - intros U V a b. refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [E [e s]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ b). intros [G [g t]].
      apply ptr. refine '(@Sig.pair _ _ (E ∩ G) _). refine '(Uniformity.inter D e g,_).
      intros i w. exact (s i (λ x r ↦ (w x r).1),t i (λ x r ↦ (w x r).2)).
    - intros V v i. refine '(PropTrunc_rec (HProp.witness (V (i,i))) _ v). intros [E [e s]].
      exact (s (i,i) (λ x _ ↦ Uniformity.diagonal D e (f i x))).
    - intros V v. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [E [e s]].
      apply ptr. refine '(@Sig.pair _ _ (converse E) _). refine '(Uniformity.inverse D e,_).
      intros [i j] w. exact (s (j,i) w).
    - intros V v. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [E [e s]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D e)). intros [G [g r]].
      apply ptr. refine '(@Sig.pair _ _ (close_on G) _). refine '(_, _).
      + apply ptr. refine '(@Sig.pair _ _ G _). exact (g,subset_refl _).
      + intros i j k p q. exact (s (i,k) (λ x a ↦ r _ _ _ (p x a) (q x a))).
  Defined.

  Definition close_entourage {E} (e : entourage D E) : entourage uniform_on (close_on E).
  Proof. apply ptr. refine '(@Sig.pair _ _ E _). exact (e,subset_refl _). Defined.

  Definition evaluation_uniform (x : X) (a : A x) :
    uniformly_continuous uniform_on D (λ i ↦ f i x).
  Proof.
    intros E e. apply ptr. refine '(@Sig.pair _ _ E _). refine '(e,_).
    exact (λ i w ↦ w x a).
  Defined.

  (** The limiting function need not belong to the given family. *)
  Definition uniform_approximation (F : Filter I) (g : X → Y)
    (c : cauchy uniform_on F)
    (h : ∏ x, A x → filter_limit (uniform_topology D) (map_filter (λ j ↦ f j x) F) (g x))
    (E : Subset (Y × Y)) (e : entourage D E) :
    belongs F (λ j ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : A x ↦ E (g x,f j x)))).
  Proof.
    pose (P := belongs F (λ j ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : A x ↦ E (g x,f j x))))).
    refine '(PropTrunc_rec (HProp.witness P) _ (Uniformity.square D e)). intros [G [d r]].
    refine '(PropTrunc_rec (HProp.witness P) _ (c _ (close_entourage d))). intros [U [u t]].
    refine '(Filter.upward F _ u). intros j b x a.
    pose (w := h x a _ (ball_neighborhood D d (g x))).
    refine '(PropTrunc_rec (HProp.witness (E (g x,f j x))) _ (Filter.proper F (Filter.inter F u w))).
    intros [l [m n]]. exact (r _ (f l x) _ n (t l j m b x a)).
  Defined.

  Definition uniform_limit_iff (F : Filter I) (i : I) :
    filter_limit (uniform_topology uniform_on) F i ↔
    (cauchy uniform_on F × (∏ x, A x →
       filter_limit (uniform_topology D) (map_filter (λ j ↦ f j x) F) (f i x))).
  Proof.
    refine '(_, _).
    - intro l. refine '(convergent_cauchy l,_). intros x a.
      exact ((filter_continuity _ _ _ i).1
        ((continuity_at_points _ _ _).1 (uniform_continuous (evaluation_uniform x a)) i) F l).
    - intros [c h]. apply ((uniform_filter_limit _ _ _).2). intros V v.
      pose (P := belongs F (ball V i)).
      refine '(PropTrunc_rec (HProp.witness P) _ v). intros [E [e s]].
      exact (Filter.upward F (λ j ↦ s (i,j)) (uniform_approximation F (f i) c h E e)).
  Defined.
End UniformConvergence.

Definition uniform_convergence {X Y I} (D : Uniformity Y) (f : I → X → Y) := uniform_on D f full.

Definition uniform_limit_continuous {X Y I} (T : Topology X) (D : Uniformity Y)
  (f : I → X → Y) (F : Filter I) (g : X → Y)
  (c : ∏ j, continuous T (uniform_topology D) (f j))
  (l : ∏ E, entourage D E → belongs F (λ j ↦ forall_hprop (λ x ↦ E (g x,f j x)))) :
  continuous T (uniform_topology D) g.
Proof.
  intros U u. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (u (g x) a)). intros [[E e] [d s]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D e)). intros [H [h m]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square h)). intros [G [dG [r t]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F (l _ dG))). intros [j w].
  pose (n := (continuity_at_points _ _ _).1 (c j) x _ (ball_neighborhood D dG (f j x))).
  refine '(neighborhood_upward (U := preimage (f j) (ball G (f j x))) _ n).
  intros y p. apply (s (g y)).
  exact (m _ (f j y) _ (r _ (f j x) _ (w x) p)
    (r _ (g y) _ (t _ _ (w y)) (Uniformity.diagonal D dG _))).
Defined.

Definition complete_functions {X Y} (D : Uniformity Y) (c : complete D)
  (s : is_set Y) (sep : uniform_separated D) :
  complete (uniform_convergence D (id (X → Y))).
Proof.
  intros F k. pose (ev := λ x (f : X → Y) ↦ f x).
  pose (v := λ x ↦ uniform_cauchy_map (evaluation_uniform D (id (X → Y)) full x One.pt) k).
  pose (r := λ x ↦ hausdorff_limit s ((uniform_hausdorff D s).1 sep)
    (map_filter (ev x) F) (c _ (v x))).
  apply ptr. refine '(@Sig.pair _ _ (λ x ↦ (r x).1) _).
  exact ((uniform_limit_iff D _ _ _ _).2 (k,λ x _ ↦ (r x).2)).
Defined.

(** A closed family contains the uniquely determined pointwise limit.
    Membership of the image is used only to prove mere convergence. *)
Definition complete_pointwise {X Y I} (D : Uniformity Y)
  (s : is_set Y) (sep : uniform_separated D) (c : complete D) (f : I → X → Y)
  (a : closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full)) :
  complete (pointwise_uniformity D f).
Proof.
  intros F k. pose (S := uniform_topology D). pose (ev := λ x i ↦ f i x).
  pose (b := (weak_cauchy (λ _ ↦ D) ev F).1 k).
  pose (r := λ x ↦ hausdorff_limit s ((uniform_hausdorff D s).1 sep)
    (map_filter (ev x) F) (c _ (b x))).
  pose (g := λ x ↦ (r x).1).
  assert (m : direct_image f full g).
  { apply (closure_of_closed a g). apply ((closure_filter _ _ _).2).
    apply ptr. refine '(@Sig.pair _ _ (map_filter f F) _). refine '(_, _).
    - exact (Filter.upward F (V := preimage f (direct_image f full)) (image_intro f full) (Filter.whole F)).
    - exact ((filter_product_limit (λ _ : X ↦ S) (map_filter f F) g).2 (λ x ↦ (r x).2)). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ m). intros [[i u] e].
  apply ptr. refine '(@Sig.pair _ _ i _).
  apply ((weak_uniform_limit (λ _ ↦ D) ev F i).2). intro x.
  exact (transport (filter_limit S (map_filter (ev x) F)) (happly e x)⁻¹%_eq (r x).2).
Defined.

Section ContinuousFunctions.
  Context {X Y : Type} (T : Topology X) (D : Uniformity Y).
  Let S := uniform_topology D.
  Let I := ContinuousMap T S.
  Let f := @ContinuousMap.map X Y T S.

  Definition complete_continuous_functions (s : is_set Y) (sep : uniform_separated D)
    (c : complete D) : complete (uniform_convergence D f).
  Proof.
    intros F k. pose (ev := λ x (i : I) ↦ f i x).
    pose (v := λ x ↦ uniform_cauchy_map (evaluation_uniform D f full x One.pt) k).
    pose (r := λ x ↦ hausdorff_limit s ((uniform_hausdorff D s).1 sep)
      (map_filter (ev x) F) (c _ (v x))).
    pose (g := λ x ↦ (r x).1).
    assert (a : continuous T S g).
    { refine '(uniform_limit_continuous T D f F g ContinuousMap.witness _).
      intros E e. pose (b := uniform_approximation D f full F g k (λ x _ ↦ (r x).2) E e).
      refine '(Filter.upward F _ b). exact (λ i w x ↦ w x One.pt). }
    pose (i := @ContinuousMap.literal X Y T S {| map := g; witness := a |}).
    apply ptr. refine '(@Sig.pair _ _ i _).
    exact ((uniform_limit_iff D f full F i).2 (k,λ x _ ↦ (r x).2)).
  Defined.
End ContinuousFunctions.
