(** * The compact-open topology and compact convergence *)
From HoTTM.Mathematics.Topology Require Export FunctionTopologies.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition compact_sets {X} (T : Topology X) := ∑ K, compact T K.
Definition compact_open_generator {X Y I} (T : Topology X) (S : Topology Y) (f : I → X → Y)
  (b : compact_sets T × (∑ V, is_open S V)) : Subset I :=
  λ i ↦ b.1.1 ⊆ preimage (f i) b.2.1.
(** @math [7.5.40] Use compact tests in the source and open sets in the target. *)
Definition compact_open {X Y I} (T : Topology X) (S : Topology Y) (f : I → X → Y) :=
  generated_topology (compact_open_generator T S f).
Definition compact_convergence {X Y I} (T : Topology X) (D : Uniformity Y) (f : I → X → Y) :=
  weak_uniformity (λ K : compact_sets T ↦ uniform_on D f K.1) (λ _ ↦ id I).

Definition compact_convergence_limit {X Y I J} (T : Topology X) (D : Uniformity Y)
  (f : I → X → Y) (L : Direction J) (p : J → I) (i : I) :
  net_limit (uniform_topology (compact_convergence T D f)) L p i ↔
  (∏ K, compact T K → net_limit (uniform_topology (uniform_on D f K)) L p i).
Proof.
  pose (E := λ K : compact_sets T ↦ uniform_on D f K.1).
  pose (g := λ _ : compact_sets T ↦ id I).
  pose (l := weak_uniform_limit E g (tail_filter L p) i).
  exact ((λ h K k ↦ l.1 h (K,k)),λ h ↦ l.2 (λ a ↦ h a.1 a.2)).
Defined.

Definition compact_open_evaluation {X Y I} (s : is_set X) (T : Topology X)
  (S : Topology Y) (f : I → X → Y) (x : X) :
  continuous (compact_open T S f) S (λ i ↦ f i x).
Proof.
  intros V v. apply (open_local _). intros i a.
  pose (b := @Sig.pair (compact_sets T) (λ _ ↦ ∑ V, is_open S V)
    (singleton s x,compact_singleton s T x) (V,v)).
  refine '(local_intro (generator_open (compact_open_generator T S f) b) _ _).
  - intros y e. exact (transport (λ z ↦ HProp.carrier (V (f i z))) e⁻¹%_eq a).
  - intros j t. exact (t x (refl _)).
Defined.

Definition pointwise_below_compact_open {X Y I} (s : is_set X) (T : Topology X)
  (S : Topology Y) (f : I → X → Y) : coarser (pointwise_topology S f) (compact_open T S f) :=
  initial_weakest _ _ _ (compact_open_evaluation s T S f).

Definition compact_open_hausdorff {X Y I} (s : is_set X) (t : is_set Y) (T : Topology X)
  {S : Topology Y} (h : hausdorff S) (f : I → X → Y) (a : injective f) : hausdorff (compact_open T S f).
Proof.
  intros i j n. apply (dne (separates (compact_open T S f) i j)). intro k.
  apply n. apply (a i j). apply (funext_equiv _ _). intro x.
  apply (dne (singleton t (f j x) (f i x))). intro m. apply k.
  exact (separate_preimage (compact_open_evaluation s T S f x) (x := i) (y := j) (h _ _ m)).
Defined.

Definition k_space {X} (T : Topology X) :=
  ∏ U : Subset X, (∏ K, compact T K → is_open (subspace T K) (preimage Sig.pr1 U)) → is_open T U.

Definition locally_compact_k_space {X} {T : Topology X} (l : locally_compact T) : k_space T.
Proof.
  intros U h. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (l x full (open_neighborhood T (open_full T) One.pt))).
  intros [K [k [n t]]]. refine '(PropTrunc_rec prop_trunc_is_prop _
    (h K k (x,neighborhood_point n) a)). intros [[G g] [b s]].
  exact (neighborhood_upward (U := K ∩ G) (V := U) (λ y w ↦ s (y,w.1) w.2)
    (neighborhood_meet T n (open_neighborhood T g b))).
Defined.

Definition k_continuity {X Y} {T : Topology X} (k : k_space T) (S : Topology Y) (f : X → Y) :
  continuous T S f ↔ (∏ K, compact T K → continuous (subspace T K) S (λ z ↦ f z.1)).
Proof.
  refine '(_, _).
  - intros c K _. exact (continuous_restriction c K).
  - intros h V v. exact (k _ (λ K a ↦ h K a V v)).
Defined.

Definition equicontinuous_at {X Y I} (T : Topology X) (D : Uniformity Y) (f : I → X → Y) (x : X) :=
  ∏ E, entourage D E → exists_merely (λ U ↦ neighborhood T x U × (∏ y, U y → ∏ i, E (f i x,f i y))).
Definition equicontinuous {X Y I} (T : Topology X) (D : Uniformity Y) (f : I → X → Y) :=
  ∏ x, equicontinuous_at T D f x.

Definition equicontinuous_members {X Y I} {T : Topology X} {D : Uniformity Y} {f : I → X → Y}
  (h : equicontinuous T D f) (i : I) : continuous T (uniform_topology D) (f i).
Proof.
  intros V v. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (v (f i x) a)). intros [[E e] [b s]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h x E e)). intros [U [u t]].
  exact (neighborhood_upward (U := U) (V := preimage (f i) V) (λ y w ↦ s _ (t y w i)) u).
Defined.

(** A compact cover reduces a family of local conditions to a finite meet. *)
Definition compact_control {X I J} {T : Topology X} {S : Topology I} {K : Subset X}
  (k : compact T K) (G : J → Subset X) (o : ∏ j, is_open T (G j)) (c : covers K G)
  (V : J → Subset I) {i} (v : ∏ j, neighborhood S i (V j)) {P : X → Subset I}
  (s : ∏ j x, G j x → (V j ⊆ P x)) :
  neighborhood S i (λ l ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : K x ↦ P x l))).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k J G o c)). intros [m t].
  refine '(neighborhood_upward (U := finite_meet V m) _ (finite_neighborhoods V v m)).
  intros l w x a. assert (b : finite_join G m x). { exact (t x a). } clear t. revert w b. elim m using FiniteMeet_rect.
  - intros _ z. exact (initial_to _ z).
  - intros j r e. exact (s j x e l r).
  - intros j p r q z d. refine '(PropTrunc_rec (HProp.witness (P x l)) _ d).
    intros [e|e]. exact (p z.1 e). exact (q z.2 e).
Defined.

(** The restriction of evaluation to a compact part of the source is
    jointly continuous. Shrink in the regular target and pull the closed
    neighborhood back to the compact part. This avoids separation
    assumptions on the domain. *)
Definition compact_open_tube {X Y I} {T : Topology X} {S : Topology Y}
  (r : regular S) (f : I → X → Y) (i : I) (c : continuous T S (f i))
  {K : Subset X} (k : compact T K) {x : X} (a : K x)
  {V : Subset Y} (v : is_open S V) (b : V (f i x)) :
  exists_merely (λ U ↦ ∑ W, (is_open T U × U x) ×
    ((is_open (compact_open T S f) W × W i) × (∏ y, U y → K y → ∏ j, W j → V (f j y)))).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base S).1 r V v _ b)).
  intros [F [d [n s]]]. pose (inc := @Sig.pr1 X (λ x ↦ HProp.carrier (K x))).
  pose (C := preimage (f i ∘ inc) F).
  pose (m := closed_compact ((compact_subspace T K).1 k) (closed_preimages (continuous_restriction c K) F d)).
  pose (p := compact_image (induced_continuous T inc) m).
  pose (j := @Sig.pair (compact_sets T) (λ _ ↦ ∑ V, is_open S V) (direct_image inc C,p) (V,v)).
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((continuity_at_points _ _ _).1 c x F n)).
  intros [U [u [z t]]]. apply ptr. refine '(@Sig.pair _ _ U _).
  refine '(@Sig.pair _ _ (compact_open_generator T S f j) _).
  refine '((u,z),_). refine '((generator_open _ j,_),_).
  - exact ((image_preimage inc C (preimage (f i) V)).2 (λ y ↦ s (f i y.1))).
  - intros y b' a' l w. exact (w y (image_intro inc C (y,a') (t y b'))).
Defined.

Section Comparison.
  Context {X Y I : Type} (T : Topology X) (D : Uniformity Y) (f : I → X → Y).
  Let S := uniform_topology D.
  Local Notation R := (compact_open T S f).
  Context (c : ∏ i, continuous T S (f i)).

  Definition compact_open_subbasic {K : Subset X} (k : compact T K)
    {V : Subset Y} (v : is_open S V) :
    is_open (uniform_topology (uniform_on D f K)) (λ i ↦ K ⊆ preimage (f i) V).
  Proof.
    pose (M := uniform_topology (uniform_on D f K)). apply (open_local M). intros i a.
    pose (J := ∑ U, ∑ W, is_open T U × (neighborhood M i W × (∏ x, U x → ∏ j, W j → K x → V (f j x)))).
    pose (G := λ m : J ↦ m.1).
    assert (b : covers K G).
    { intros x t. refine '(PropTrunc_rec prop_trunc_is_prop _ (v (f i x) (a x t))).
      intros [[H h] [l s]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D h)).
      intros [A [d r]].
      refine '(PropTrunc_rec prop_trunc_is_prop _
        ((continuity_at_points _ _ _).1 (c i) x _ (ball_neighborhood D d (f i x)))).
      intros [U [u [w p]]].
      pose (n := ball_neighborhood (uniform_on D f K) (close_entourage D f K d) i).
      apply ptr. refine '(@Sig.pair _ _ (U,(_,(u,(n,_)))) w).
      intros y e j m b'. apply (s _). exact (r _ (f i y) _ (p y e) (m y b')). }
    refine '(neighborhood_upward _ (compact_control k G (λ j ↦ j.2.2.1) b (λ j ↦ j.2.1) (λ j ↦ j.2.2.2.1)
      (P := λ x j ↦ forall_hprop (λ _ : K x ↦ V (f j x))) (λ j ↦ j.2.2.2.2))).
    exact (λ j w x z ↦ w x z z).
  Defined.

  Definition compact_open_uniform {K : Subset X} (k : compact T K) :
    coarser (uniform_topology (uniform_on D f K)) R.
  Proof.
    intros U u. apply (open_local R). intros i a.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (u i a)). intros [[W w] [b s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [V [v l]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square v)). intros [H [h [r t]]].
    pose (P := λ x j ↦ forall_hprop (λ _ : K x ↦ V (f i x,f j x))).
    (** Keep the cover index below the universe of the compactness
        test. Its neighborhoods quantify over all compact subsets. *)
    pose (N := λ Z ↦ neighborhood R i Z).
    pose (small := λ Z ↦ decided_truth (N Z) (lem _)).
    pose (spec := λ Z ↦ decided_truth_spec (N Z) (lem _)).
    pose (J := ∑ G, ∑ Z, is_open T G × (small Z × (∏ x, G x → Z ⊆ P x))).
    pose (B := λ m : J ↦ m.1).
    assert (d : covers K B).
    { intros x e. refine '(PropTrunc_rec prop_trunc_is_prop _ (ball_neighborhood D h (f i x))).
      intros [A [o [p q]]]. refine '(PropTrunc_rec prop_trunc_is_prop _
        (compact_open_tube (uniform_regular D) f i (c i) k e o p)).
      intros [G [Z [[g b'] [[z m] y]]]]. apply ptr.
      refine '(@Sig.pair _ _ (G,(Z,(g,((spec Z).2 (open_neighborhood _ z m),_)))) b').
      intros x' j j' n e'. exact (r _ (f i x) _
        (t _ _ (q _ (y _ j e' i m))) (q _ (y _ j e' j' n))). }
    refine '(neighborhood_upward _ (compact_control k B (λ j ↦ j.2.2.1) d (λ j ↦ j.2.1)
      (λ j ↦ (spec _).1 j.2.2.2.1) (P := P) (λ j ↦ j.2.2.2.2))).
    exact (λ j m ↦ s j (l (i,j) (λ x e ↦ m x e e))).
  Defined.

  Definition compact_open_comparison :
    coarser R (uniform_topology (compact_convergence T D f)) ×
    coarser (uniform_topology (compact_convergence T D f)) R.
  Proof.
    pose (E := λ K : compact_sets T ↦ uniform_on D f K.1).
    pose (g := λ _ : compact_sets T ↦ id I).
    pose (p := weak_uniform_topology E g).
    refine '(_, _).
    - apply (generated_least _). intros [[K k] [V v]].
      exact (p.2 _ (initial_maps_continuous (λ j ↦ uniform_topology (E j)) g (K,k) _
        (compact_open_subbasic k v))).
    - intros U u. exact (initial_weakest R (λ j ↦ uniform_topology (E j)) g
        (λ j ↦ compact_open_uniform j.2) U (p.1 U u)).
  Defined.
End Comparison.

Definition compact_open_eq {X Y I} (T : Topology X) (D : Uniformity Y)
  (f : I → X → Y) (c : ∏ i, continuous T (uniform_topology D) (f i)) :
  compact_open T (uniform_topology D) f = uniform_topology (compact_convergence T D f).
Proof.
  pose (p := compact_open_comparison T D f c).
  exact (topology_ext _ _ p.1 p.2).
Defined.

(** Compact convergence on a k-space. Obtain the candidate by evaluation
    on singletons, then test its continuity on each compact subspace. *)
Section CompactConvergence.
  Context {X Y : Type} (T : Topology X) (D : Uniformity Y).
  Let S := uniform_topology D.
  Let I := ContinuousMap T S.
  Let f := @ContinuousMap.map X Y T S.
  Let E (K : compact_sets T) := uniform_on D f K.1.

  Definition complete_compact_convergence (s : is_set X) (t : is_set Y)
    (h : k_space T) (sep : uniform_separated D) (c : complete D) :
    complete (compact_convergence T D f).
  Proof.
    intros F k.
    pose (v := (weak_cauchy E (λ _ ↦ id I) F).1 k).
    pose (ev := λ x (i : I) ↦ f i x).
    assert (p : ∏ x, cauchy D (map_filter (ev x) F)).
    { intro x. exact (uniform_cauchy_map (evaluation_uniform D f (singleton s x) x (refl _))
        (F := F) (v (_,compact_singleton s T x))). }
    pose (r := λ x ↦ hausdorff_limit t ((uniform_hausdorff D t).1 sep)
      (map_filter (ev x) F) (c _ (p x))).
    pose (g := λ x ↦ (r x).1).
    assert (a : continuous T S g).
    { apply ((k_continuity h S g).2). intros K b.
      refine '(uniform_limit_continuous (subspace T K) D (λ i z ↦ f i z.1) F (λ z ↦ g z.1)
        (λ i ↦ continuous_restriction (ContinuousMap.witness i) K) _).
      intros V d. pose (m := uniform_approximation D f K F g (v (K,b)) (λ x _ ↦ (r x).2) V d).
      refine '(Filter.upward F _ m). exact (λ i w z ↦ w z.1 z.2). }
    pose (i := @ContinuousMap.literal X Y T S {| map := g; witness := a |}).
    apply ptr. refine '(@Sig.pair _ _ i _).
    apply ((weak_uniform_limit E (λ _ ↦ id I) F i).2). intro K.
    exact ((uniform_limit_iff D f K.1 F i).2 (v K,λ x _ ↦ (r x).2)).
  Defined.
End CompactConvergence.
