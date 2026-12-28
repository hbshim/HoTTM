(** * Compactness of a family of functions *)
From HoTTM.Mathematics.Topology Require Export CompactOpen.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition relatively_compact {X} (T : Topology X) (A : Subset X) :=
  exists_merely (λ K ↦ compact T K × (A ⊆ K)).

Definition compact_closure {X} {T : Topology X} (h : hausdorff T) (A : Subset X) :
  relatively_compact T A → compact T (closure T A).
Proof.
  intro w. refine '(PropTrunc_rec _ _ w).
  - exact (prop_valued_pi_is_prop (λ J ↦ prop_valued_pi_is_prop (λ B ↦
      prop_valued_pi_is_prop (λ o ↦ prop_valued_pi_is_prop (λ c ↦ prop_trunc_is_prop))))).
  - intros [K [k t]]. exact (compact_closure_in k (closure_least T (compact_closed h k) t)).
Defined.

Definition compact_range_limit {X I} {S : Topology X} (f : I → X)
  (r : relatively_compact S (direct_image f full)) {F : Filter I} (u : ultrafilter F) :
  exists_merely (λ x ↦ filter_limit S (map_filter f F) x).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ r). intros [K [k s]].
  pose (g := λ i ↦ @Sig.pair _ (λ x ↦ HProp.carrier (K x)) (f i) (s _ (image_intro f full i One.pt))).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (compact_ultra ((compact_subspace S K).1 k) _ (map_ultra g u))).
  intros [x l]. apply ptr. refine '(@Sig.pair _ _ x.1 _).
  pose (c := induced_continuous S (@Sig.pr1 X (λ y ↦ HProp.carrier (K y)))).
  exact ((filter_continuity _ _ _ x).1 ((continuity_at_points _ _ _).1 c x) _ l).
Defined.

Definition range_closed {X Y I} {T : Topology I} {S : Topology Y}
  (s : is_set Y) (h : hausdorff S) (f : I → X → Y)
  (k : compact_space T) (c : ∏ x, continuous T S (λ i ↦ f i x)) :
  closed (product_topology (λ _ : X ↦ S)) (direct_image f full).
Proof.
  exact (compact_closed (hausdorff_product (λ _ : X ↦ S) (λ _ ↦ s) (λ _ ↦ h))
    (compact_image ((product_universal T (λ _ : X ↦ S) f).2 c) k)).
Defined.

Definition compact_pointwise_ranges {X Y I} {T : Topology I} {S : Topology Y}
  (f : I → X → Y) (k : compact_space T) (c : ∏ x, continuous T S (λ i ↦ f i x)) (x : X) :
  relatively_compact S (direct_image (λ i ↦ f i x) full).
Proof.
  apply ptr. refine '(@Sig.pair _ _ (direct_image (λ i ↦ f i x) full) _).
  exact (compact_image (c x) k,subset_refl _).
Defined.

Definition pointwise_ultra_compact {X Y I} (S : Topology Y) (f : I → X → Y)
  (c : closed (product_topology (λ _ : X ↦ S)) (direct_image f full))
  (r : ∏ x, relatively_compact S (direct_image (λ i ↦ f i x) full))
  (s : is_set Y) (sep : hausdorff S) : ultra_compact (pointwise_topology S f).
Proof.
  intros F u. pose (v := λ x i ↦ f i x).
  pose (p := λ x ↦ hausdorff_limit s sep (map_filter (v x) F)
    (compact_range_limit (v x) (r x) u)).
  pose (g := λ x ↦ (p x).1). pose (l := λ x ↦ (p x).2).
  pose (T := product_topology (λ _ : X ↦ S)). pose (A := direct_image f full).
  assert (w : A g).
  { apply (closure_of_closed c g). apply ((closure_filter T A g).2). apply ptr.
    refine '(@Sig.pair _ _ (map_filter f F) _). refine '(_, _).
    - exact (Filter.upward F (V := preimage f A) (image_intro f full) (Filter.whole F)).
    - exact ((filter_product_limit (λ _ : X ↦ S) (map_filter f F) g).2 l). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [[i a] e].
  apply ptr. refine '(@Sig.pair _ _ i _).
  apply ((filter_initial_limit _ _ _ _).2). intro x.
  exact (transport (filter_limit S (map_filter (v x) F)) (happly e x)⁻¹%_eq (l x)).
Defined.

Definition pointwise_compact {X Y I} (S : Topology Y) (f : I → X → Y)
  (c : closed (product_topology (λ _ : X ↦ S)) (direct_image f full))
  (r : ∏ x, relatively_compact S (direct_image (λ i ↦ f i x) full))
  (s : is_set Y) (sep : hausdorff S)
  (z : ∏ F : Filter I, exists_merely (λ G ↦ finer F G × ultrafilter G)) : compact_space (pointwise_topology S f) :=
  ultra_to_compact (pointwise_ultra_compact S f c r s sep) z.

Definition equicontinuous_on_compacts {X Y I} (T : Topology X) (D : Uniformity Y) (f : I → X → Y) :=
  ∏ K, compact T K → ∏ x, K x → ∏ E, entourage D E →
    exists_merely (λ U ↦ neighborhood T x U × (∏ y, K y → U y → ∏ i, E (f i x,f i y))).

Definition compact_equicontinuous_test {X Y I} {T : Topology X} {D : Uniformity Y} {f : I → X → Y}
  (h : equicontinuous_on_compacts T D f) :
  coarser (compact_open T (uniform_topology D) f) (pointwise_topology (uniform_topology D) f).
Proof.
  pose (S := uniform_topology D). pose (R := pointwise_topology S f).
  apply (generated_least R). intros [[K k] [V v]]. apply (open_local R). intros i a.
  pose (J := ∑ U, ∑ W, is_open T U × (neighborhood R i W × (∏ x, U x → ∏ j, W j → K x → V (f j x)))).
  pose (G := λ m : J ↦ m.1).
  assert (c : covers K G).
  { intros x b. refine '(PropTrunc_rec prop_trunc_is_prop _ (v (f i x) (a x b))). intros [[E e] [z s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D e)). intros [H [d r]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h K k x b H d)). intros [A [n t]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [U [u [w l]]].
    pose (g := initial_maps_continuous (λ _ : X ↦ S) (λ x i ↦ f i x) x).
    pose (m := (continuity_at_points _ _ _).1 g i _ (ball_neighborhood D d (f i x))).
    apply ptr. refine '(@Sig.pair _ _ (U,(_,(u,(m,_)))) w).
    intros y q j p b'. exact (s _ (r _ (f j x) _ p (t y b' (l y q) j))). }
  pose (P := λ x j ↦ forall_hprop (λ _ : K x ↦ V (f j x))).
  refine '(neighborhood_upward _ (compact_control k G (λ m ↦ m.2.2.1) c (λ m ↦ m.2.1)
    (λ m ↦ m.2.2.2.1) (P := P) (λ m ↦ m.2.2.2.2))).
  exact (λ j p x b ↦ p x b b).
Defined.

Definition equicontinuous_compact_open {X Y I} {T : Topology X} {D : Uniformity Y} {f : I → X → Y}
  (h : equicontinuous T D f) :
  coarser (compact_open T (uniform_topology D) f) (pointwise_topology (uniform_topology D) f).
Proof.
  apply compact_equicontinuous_test. intros K k x a E e.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h x E e)). intros [U [n t]].
  apply ptr. exact (@Sig.pair _ _ U (n,λ y _ ↦ t y)).
Defined.

Definition ascoli_sufficient {X Y I} (T : Topology X) (D : Uniformity Y) (f : I → X → Y)
  (c : closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full))
  (r : ∏ x, relatively_compact (uniform_topology D) (direct_image (λ i ↦ f i x) full))
  (h : equicontinuous_on_compacts T D f)
  (s : is_set Y) (sep : hausdorff (uniform_topology D))
  (z : ∏ F : Filter I, exists_merely (λ G ↦ finer F G × ultrafilter G)) : compact_space (compact_open T (uniform_topology D) f) :=
  λ J B o ↦ pointwise_compact _ f c r s sep z J B (λ j ↦ compact_equicontinuous_test h _ (o j)).

(** On a compact part of the domain, a small oscillation bound for one
    function holds throughout a compact-open neighborhood of it. The
    compactness of the family then makes the bound simultaneous. *)
Definition compact_open_equicontinuous {X Y I} {T : Topology X} {D : Uniformity Y}
  (f : I → X → Y) (c : ∏ i, continuous T (uniform_topology D) (f i))
  (k : compact_space (compact_open T (uniform_topology D) f)) :
  equicontinuous_on_compacts T D f.
Proof.
  intros K a x b E e. pose (S := uniform_topology D). pose (R := compact_open T S f).
  pose (P := λ i y ↦ forall_hprop (λ _ : K y ↦ E (f i x,f i y))).
  pose (J := ∑ U, ∑ W, is_open R U × (neighborhood T x W × (∏ i, U i → W ⊆ P i))).
  pose (G := λ j : J ↦ j.1).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square e)). intros [H [d [r t]]].
  assert (cover_f : covers full G).
  { intros i _. refine '(PropTrunc_rec prop_trunc_is_prop _ (ball_neighborhood D d (f i x))).
    intros [V [v [w s]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _
      (compact_open_tube (uniform_regular D) f i (c i) a b v w)).
    intros [U [Z [[o q] [[z m] p]]]]. apply ptr.
    refine '(@Sig.pair _ _ (Z,(U,(z,(open_neighborhood T o q,_)))) m).
    intros j e' y u b'. exact (r _ (f i x) _
      (t _ _ (s _ (p x q b j e'))) (s _ (p y u b' j e'))). }
  pose (m := compact_control k G (λ j ↦ j.2.2.1) cover_f (λ j ↦ j.2.1)
    (λ j ↦ j.2.2.2.1) (P := P) (λ j ↦ j.2.2.2.2)).
  apply ptr. refine '(@Sig.pair _ _ (λ y ↦ forall_hprop (λ i ↦ forall_hprop (λ _ : full i ↦ P i y))) _).
  refine '(m,_). exact (λ y a' u i ↦ u i One.pt a').
Defined.

Definition ascoli_necessary {X Y I} {T : Topology X} {D : Uniformity Y}
  (s : is_set X) (t : is_set Y) (sep : hausdorff (uniform_topology D))
  (f : I → X → Y) (c : ∏ i, continuous T (uniform_topology D) (f i))
  (k : compact_space (compact_open T (uniform_topology D) f)) :
  closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full) ×
  ((∏ x, relatively_compact (uniform_topology D) (direct_image (λ i ↦ f i x) full)) ×
   equicontinuous_on_compacts T D f).
Proof.
  pose (ev := compact_open_evaluation s T (uniform_topology D) f).
  exact (range_closed t sep f k ev,
    (compact_pointwise_ranges f k ev,compact_open_equicontinuous f c k)).
Defined.
