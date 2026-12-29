(** * Compact subsets and local compactness *)
From HoTTM.Mathematics.Topology Require Export Compactness Homeomorphisms.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition compact_separation {X} {T : Topology X} {A B : Subset X} (k : compact T A)
  (sep : ∏ x, A x → exists_merely (λ U : Subset X ↦ ∑ V : Subset X, (is_open T U × U x) ×
    ((is_open T V × (B ⊆ V)) × disjoint U V))) : separated_opens T A B.
Proof.
  pose (J := ∑ U, ∑ V, is_open T U × ((is_open T V × (B ⊆ V)) × disjoint U V)).
  pose (G := λ i : J ↦ i.1). pose (H := λ i : J ↦ i.2.1).
  assert (c : covers A G).
  { intros x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (sep x a)).
    intros [U [V [[u b] t]]]. apply ptr. exact (@Sig.pair _ _ (U,(V,(u,t))) b). }
  pose (o := λ i : J ↦ i.2.2.1).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k J G o c)). intros [m s].
  apply ptr. refine '(@Sig.pair _ _ (finite_join G m) _). refine '(@Sig.pair _ _ (finite_meet H m) _).
  refine '((finite_join_open o m,s),_).
  refine '((finite_meet_open T H (λ i ↦ i.2.2.2.1.1) m,_),_).
  - clear s. elim m using FiniteMeet_rect.
    + exact (λ _ _ ↦ One.pt).
    + exact (λ i ↦ i.2.2.2.1.2).
    + intros i p j q x a. exact (p x a,q x a).
  - clear s. elim m using FiniteMeet_rect.
    + exact (λ _ w ↦ w.1).
    + exact (λ i ↦ i.2.2.2.2).
    + intros i p j q x w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w.1). intros [a|b].
      * exact (p x (a,w.2.1)).
      * exact (q x (b,w.2.2)).
Defined.

Definition point_compact_separation {X} {T : Topology X} (h : hausdorff T) {A : Subset X}
  (k : compact T A) (x : X) (n : A x → 0) :
  exists_merely (λ U : Subset X ↦ ∑ V : Subset X, (is_open T U × U x) ×
    ((is_open T V × (A ⊆ V)) × disjoint U V)).
Proof.
  pose (P := λ y : X ↦ merely (y = x)).
  assert (s : separated_opens T A P).
  { apply (compact_separation k). intros y a. refine '(PropTrunc_rec prop_trunc_is_prop _
      (h y x (λ e ↦ n (transport (λ z ↦ HProp.carrier (A z)) e a)))).
    intros [U [V [u [[v b] d]]]]. apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _).
    refine '(u,((v,_),d)). intros z e. refine '(PropTrunc_rec (HProp.witness (V z)) _ e).
    intro p. exact (transport (λ t ↦ HProp.carrier (V t)) p⁻¹%_eq b). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ s). intros [V [U [v [[u t] d]]]].
  apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _).
  exact ((u,t x (ptr (refl _))),(v,λ y (w : (U ∩ V) y) ↦ d y (w.2,w.1))).
Defined.

(** @math [7.4.20] A compact subset of a Hausdorff space is closed. *)
Definition compact_closed {X} {T : Topology X} (h : hausdorff T) {A : Subset X}
  (k : compact T A) : closed T A.
Proof.
  apply (open_local T). intros x n. refine '(PropTrunc_rec prop_trunc_is_prop _
    (point_compact_separation h k x n)). intros [U [V [[u a] [[v t] d]]]].
  exact (local_intro (U := complement A) u a (λ y b e ↦ d y (b,t y e))).
Defined.

Definition disjoint_compact_separation {X} {T : Topology X} (h : hausdorff T) {A B : Subset X}
  (a : compact T A) (b : compact T B) (d : disjoint A B) : separated_opens T A B :=
  compact_separation a (λ x u ↦ point_compact_separation h b x (λ v ↦ d x (u,v))).

Definition compact_hausdorff_normal {X} {T : Topology X} (k : compact_space T) (h : hausdorff T) :
  normal T := λ A B a b ↦ disjoint_compact_separation h (closed_compact k a) (closed_compact k b).

Definition compact_closed_map {X Y} {T : Topology X} {S : Topology Y} (k : compact_space T)
  (h : hausdorff S) {f : X → Y} (c : continuous T S f) : closed_map T S f :=
  λ V v ↦ compact_closed h (compact_image c (closed_compact k v)).

(** @math [7.4.70] A continuous equivalence from compact to Hausdorff has continuous inverse. *)
Definition compact_homeomorphism {X Y} {T : Topology X} {S : Topology Y} (k : compact_space T)
  (h : hausdorff S) (e : X ≃ Y) (c : continuous T S e) : Homeomorphism T S :=
  Homeomorphism.literal {| homeo_equiv := e; homeo_continuous := c;
    homeo_inverse_continuous := (inverse_continuous_iff_closed T S e).2 (compact_closed_map k h c) |}.

Definition pull_finite_join {X Y J} (f : X → Y) (B : J → Subset Y) (m : FiniteMeet J) :
  preimage f (finite_join B m) ⊆ finite_join (λ j ↦ preimage f (B j)) m.
Proof.
  elim m using FiniteMeet_rect.
  - exact (λ _ ↦ initial_to _).
  - exact (λ _ ↦ subset_refl _).
  - intros i p j q x w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|b].
    + exact (ptr (Sum.inl (p x a))).
    + exact (ptr (Sum.inr (q x b))).
Defined.

(** A compact subset contained in A stays compact when viewed inside A.
    Refine by all ambient witnesses instead of choosing one for each open. *)
Definition compact_trace {X} {T : Topology X} (A : Subset X)
  {K : Subset X} (k : compact T K) (t : K ⊆ A) :
  compact (subspace T A) (preimage Sig.pr1 K).
Proof.
  pose (f := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))).
  intros J B o c. pose (I := ∑ j, ∑ U, is_open T U × (preimage f U ⊆ B j)).
  pose (G := λ i : I ↦ i.2.1).
  assert (v : covers K G).
  { intros x a. pose (z := @Sig.pair X (λ x ↦ HProp.carrier (A x)) x (t x a)).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (c z a)). intros [j b].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (o j z b)). intros [[U u] [w s]].
    apply ptr. exact (@Sig.pair _ _ (j,(U,(u,s))) w). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k I G (λ i ↦ i.2.2.1) v)). intros [m s].
  refine '(finite_refinement_cover (B := λ i ↦ preimage f (G i)) _ _).
  - intro i. apply ptr. exact (@Sig.pair _ _ i.1 i.2.2.2).
  - apply ptr. refine '(@Sig.pair _ _ m _). intros z a. exact (pull_finite_join f G m z (s _ a)).
Defined.

Definition compact_subspace {X} (T : Topology X) (A : Subset X) :
  compact T A ↔ compact_space (subspace T A).
Proof.
  pose (f := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))). refine '(_, _).
  - intros k J B o c. refine '(PropTrunc_rec prop_trunc_is_prop _
      (compact_trace A k (subset_refl _) J B o (λ z _ ↦ c z One.pt))).
    intros [m t]. apply ptr. refine '(@Sig.pair _ _ m _). exact (λ z _ ↦ t z z.2).
  - intros k J B o c.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (k J (λ j ↦ preimage f (B j))
      (λ j ↦ induced_continuous T f _ (o j)) (λ z _ ↦ c _ z.2))). intros [m s].
    apply ptr. refine '(@Sig.pair _ _ m _). intros x a. exact (finite_join_map f B m (x,a) (s (x,a) One.pt)).
Defined.

Definition locally_compact {X} (T : Topology X) :=
  ∏ x U, neighborhood T x U → exists_merely (λ K ↦ compact T K × (neighborhood T x K × (K ⊆ U))).

Definition locally_compact_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (o : open_map T S f) (onto : surjective f) (h : locally_compact T) :
  locally_compact S.
Proof.
  intros y U u. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x e].
  pose (n := transport (λ z ↦ HProp.carrier (neighborhood S z U)) e⁻¹%_eq u).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h x _ ((continuity_at_points _ _ _).1 c x U n))).
  intros [K [k [v t]]]. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [G [g [a l]]].
  apply ptr. refine '(@Sig.pair _ _ (direct_image f K) _). refine '(compact_image c k,_).
  refine '(_, _).
  - exact (local_intro (o G g) (ptr {| Fiber.point := (x,a); Fiber.eq := e |}) (image_monotone f l)).
  - exact ((image_preimage f K U).2 t).
Defined.

Definition compact_neighborhoods {X} {T : Topology X} (h : hausdorff T) :
  locally_compact T ↔ (∏ x, exists_merely (λ K ↦ compact T K × neighborhood T x K)).
Proof.
  refine '(_, _).
  - intros l x. refine '(PropTrunc_rec prop_trunc_is_prop _ (l x full (open_neighborhood T (open_full T) One.pt))).
    intros [K [k [a s]]]. apply ptr. exact (@Sig.pair _ _ K (k,a)).
  - intros l x U u. refine '(PropTrunc_rec prop_trunc_is_prop _ (l x)). intros [K [k a]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ u). intros [G [g [b t]]].
    pose (d := closed_meet T (compact_closed h k) (closed_complement T g)).
    pose (r := compact_closed_subset k d (λ y w ↦ w.1)).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (point_compact_separation h r x (λ w ↦ w.2 b))).
    intros [V [W [[v e] [[w s] f]]]].
    apply ptr. refine '(@Sig.pair _ _ (K ∩ complement W) _).
    refine '(compact_closed_subset k (closed_meet T (compact_closed h k) (closed_complement T w)) (λ _ z ↦ z.1),_).
    refine '(_, _).
    + exact (neighborhood_meet T a (local_intro (U := complement W) v e (λ y p q ↦ f y (p,q)))).
    + intros y z. apply (t y). apply (dne (G y)). intro n. exact (z.2 (s y (z.1,n))).
Defined.

Definition compact_locally_compact {X} {T : Topology X} (k : compact_space T) (h : hausdorff T) :
  locally_compact T.
Proof.
  apply ((compact_neighborhoods h).2). intro x. apply ptr. refine '(@Sig.pair _ _ full _).
  exact (k,open_neighborhood T (open_full T) One.pt).
Defined.

Definition locally_compact_open {X} {T : Topology X} (l : locally_compact T)
  {A : Subset X} (a : is_open T A) : locally_compact (subspace T A).
Proof.
  intros z U u. pose (n := (relative_neighborhood T A z U).1 u).
  refine '(PropTrunc_rec prop_trunc_is_prop _
    (l z.1 _ (neighborhood_meet T (open_neighborhood T a z.2) n))).
  intros [K [k [v t]]]. apply ptr. refine '(@Sig.pair _ _ (preimage Sig.pr1 K) _).
  pose (f := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))).
  exact (compact_trace A k (λ y b ↦ (t y b).1),
    ((continuity_at_points _ _ _).1 (induced_continuous T f) z K v,λ y b ↦ mem_eq (extension_trace A U) y (t _ b).2)).
Defined.

Definition locally_compact_closed {X} {T : Topology X} (h : hausdorff T) (l : locally_compact T)
  {A : Subset X} (a : closed T A) : locally_compact (subspace T A).
Proof.
  apply ((compact_neighborhoods (hausdorff_subspace h A)).2). intro z.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((compact_neighborhoods h).1 l z.1)).
  intros [K [k n]].
  pose (r := compact_closed_subset k (closed_meet T (compact_closed h k) a) (λ y w ↦ w.1)).
  pose (f := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))).
  apply ptr. refine '(@Sig.pair _ _ (preimage f (K ∩ A)) _).
  refine '(compact_trace A r (λ y w ↦ w.2),_).
  refine '(neighborhood_upward _ ((continuity_at_points _ _ _).1 (induced_continuous T f) z K n)).
  exact (λ y w ↦ (w,y.2)).
Defined.
