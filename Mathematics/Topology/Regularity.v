(** * Regular and normal spaces *)
From HoTTM.Mathematics.Topology Require Export Separation.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition separated_opens {X} (T : Topology X) (A B : Subset X) :=
  exists_merely (λ U : Subset X ↦ ∑ V : Subset X, (is_open T U × (A ⊆ U)) ×
    ((is_open T V × (B ⊆ V)) × disjoint U V)).
Definition regular {X} (T : Topology X) :=
  ∏ A, closed T A → ∏ x, (A x → 0) →
    exists_merely (λ U : Subset X ↦ ∑ V : Subset X, (is_open T U × U x) ×
      ((is_open T V × (A ⊆ V)) × disjoint U V)).
Definition normal {X} (T : Topology X) :=
  ∏ A B, closed T A → closed T B → disjoint A B → separated_opens T A B.
Definition t3 {X} (T : Topology X) := regular T × t1 T.
Definition t4 {X} (T : Topology X) := normal T × t1 T.

Definition t4_t3 {X} (s : is_set X) {T : Topology X} (h : t4 T) : t3 T.
Proof.
  refine '(_, _). 2: exact h.2. intros A a x n.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h.1 (singleton s x) A ((t1_singletons s T).1 h.2 x) a
    (λ y w ↦ n (transport (λ z ↦ HProp.carrier (A z)) w.1 w.2)))).
  intros [U [V [[u t] b]]]. apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _).
  exact ((u,t x (refl x)),b).
Defined.

Definition t3_hausdorff {X} (s : is_set X) {T : Topology X} (h : t3 T) : hausdorff T.
Proof.
  intros x y n. refine '(PropTrunc_rec prop_trunc_is_prop _ (h.1 _ ((t1_singletons s T).1 h.2 y) x n)).
  intros [U [V [a [[v t] d]]]]. apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _).
  exact (a,((v,t y (refl y)),d)).
Defined.

Definition closed_neighborhood {X} (T : Topology X) (x : X) (U : Subset X) :=
  exists_merely (λ F : Subset X ↦ closed T F × (neighborhood T x F × (F ⊆ U))).

Definition regular_closed_base {X} (T : Topology X) :
  regular T ↔ (∏ U, is_open T U → ∏ x, U x → closed_neighborhood T x U).
Proof.
  refine '(_, _).
  - intros h U u x a. refine '(PropTrunc_rec prop_trunc_is_prop _
      (h _ (closed_complement T u) x (λ n ↦ n a))). intros [G [H [[g b] [[k s] d]]]].
    apply ptr. refine '(@Sig.pair _ _ (complement H) _).
    refine '(closed_complement T k,(_, _)).
    + exact (local_intro (U := complement H) g b (λ z r t ↦ d z (r,t))).
    + intros y n. exact (dne (U y) (λ m ↦ n (s y m))).
  - intros h A a x n. refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ a x n)).
    intros [F [c [v s]]]. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [G [g [b t]]].
    apply ptr. refine '(@Sig.pair _ _ G _). refine '(@Sig.pair _ _ (complement F) _).
    exact ((g,b),((c,λ y e f ↦ s y f e),λ y (w : (G ∩ complement F) y) ↦ w.2 (t y w.1))).
Defined.

Definition regular_shrink {X} (T : Topology X) :
  regular T ↔ (∏ U, is_open T U → ∏ x, U x →
    exists_merely (λ G : Subset X ↦ is_open T G × (G x × (closure T G ⊆ U)))).
Proof.
  refine '(_, _).
  - intros h U u x a. refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base T).1 h U u x a)).
    intros [F [c [v s]]]. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [G [g [b t]]].
    apply ptr. refine '(@Sig.pair _ _ G _). exact (g,(b,λ y w ↦ s y (w F c t))).
  - intros h A a x n. refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ a x n)). intros [G [g [b s]]].
    pose (I := classical_interiors T). pose (V := small_interior I (complement G)).
    apply ptr. refine '(@Sig.pair _ _ G _). refine '(@Sig.pair _ _ V _).
    refine '((g,b),((interior_open I _,_),_)).
    + intros y e. exact ((interior_spec I _ y).2 (exterior_of_not_closure (T := T) (A := G)
        (x := y) (λ c ↦ s y c e))).
    + intros y w. exact (small_interior_below I (complement G) y w.2 w.1).
Defined.

Definition normal_shrink {X} {T : Topology X} (h : normal T) {A U : Subset X}
  (a : closed T A) (u : is_open T U) (s : A ⊆ U) :
  exists_merely (λ G : Subset X ↦ is_open T G × ((A ⊆ G) × (closure T G ⊆ U))).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h A _ a (closed_complement T u) (λ x w ↦ w.2 (s x w.1)))).
  intros [G [V [[g t] [[v r] d]]]]. apply ptr. refine '(@Sig.pair _ _ G _).
  refine '(g,(t,_)). intros x c. apply (dne (U x)). intro n.
  exact (c (complement V) (closed_complement T v) (λ y b e ↦ d y (b,e)) (r x n)).
Defined.

Definition induced_regular {X Y} {S : Topology Y} (r : regular S) (f : X → Y) :
  regular (induced_topology S f).
Proof.
  apply ((regular_closed_base _).2). intros U u x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (u x a)). intros [[G g] [b t]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base S).1 r G g (f x) b)).
  intros [F [c [v s]]]. apply ptr. refine '(@Sig.pair _ _ (preimage f F) _).
  pose (k := induced_continuous S f). exact (closed_preimages k F c,
    ((continuity_at_points _ _ _).1 k x F v,λ z h ↦ t z (s _ h))).
Defined.

Definition regular_product {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (r : ∏ j, regular (S j)) : regular (product_topology S).
Proof.
  pose (T := product_topology S).
  pose (B := initial_subbasis S (λ j (z : ∏ i, Y i) ↦ z j)).
  apply ((regular_closed_base T).2). intros U u x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (u x a)). intros [m [b s]].
  assert (v : closed_neighborhood T x (finite_meet B m)).
  { clear s. revert b. elim m using FiniteMeet_rect.
    - intros _. apply ptr. refine '(@Sig.pair _ _ full _).
      exact (closed_full T,(open_neighborhood T (open_full T) One.pt,subset_refl _)).
    - intros [j [G g]] t.
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base _).1 (r j) G g _ t)).
      intros [F [c [v s]]]. pose (k := projection_continuous S j).
      apply ptr. refine '(@Sig.pair _ _ (λ z : ∏ i, Y i ↦ F (z j)) _).
      exact (closed_preimages k F c,((continuity_at_points _ _ _).1 k x F v,λ z ↦ s (z j))).
    - intros i p j q t. refine '(PropTrunc_rec prop_trunc_is_prop _ (p t.1)). intros [F [c [v l]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (q t.2)). intros [H [d [w k]]].
      apply ptr. refine '(@Sig.pair _ _ (F ∩ H) _).
      exact (closed_meet T c d,(neighborhood_meet T v w,λ z e ↦ (l z e.1,k z e.2))). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [F [c [n l]]].
  apply ptr. refine '(@Sig.pair _ _ F _). exact (c,(n,λ z e ↦ s z (l z e))).
Defined.

Definition regular_open_closed_image {X Y} {T : Topology X} {S : Topology Y}
  (h : regular T) {f : X → Y} (c : continuous T S f) (o : open_map T S f)
  (k : closed_map T S f) (onto : surjective f) : regular S.
Proof.
  apply ((regular_closed_base S).2). intros U u y b.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x e].
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base T).1 h _ (c U u) x
    (transport (λ z ↦ HProp.carrier (U z)) e⁻¹%_eq b))). intros [F [a [n t]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [G [g [w l]]].
  apply ptr. refine '(@Sig.pair _ _ (direct_image f F) _).
  refine '(k F a,_). refine '(_, _). 2: exact ((image_preimage _ _ _).2 t).
  exact (local_intro (o G g) (ptr {| Fiber.point := (x,w); Fiber.eq := e |}) (image_monotone f l)).
Defined.

(** A closed map turns the condition that the whole fiber lies in U
    into an open condition on the target. *)
Definition normal_closed_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (h : normal T) (c : continuous T S f) (q : closed_map T S f) (p : surjective f) :
  normal S.
Proof.
  intros A B a b d.
  refine '(PropTrunc_rec prop_trunc_is_prop _
    (h _ _ (closed_preimages c A a) (closed_preimages c B b) (λ x ↦ d (f x)))).
  intros [U [V [[u l] [[v r] e]]]].
  pose (inside := λ W ↦ complement (direct_image f (complement W))).
  assert (s : ∏ C W, (preimage f C ⊆ W) → (C ⊆ inside W)).
  { intros C W t y w m. refine '(PropTrunc_rec (HProp.witness empty_prop) _ m).
    intros [[x n] z]. exact (n (t x (transport (λ j ↦ HProp.carrier (C j)) z⁻¹%_eq w))). }
  apply ptr. refine '(@Sig.pair _ _ (inside U) _). refine '(@Sig.pair _ _ (inside V) _).
  refine '((q _ (closed_complement T u),s A U l),_).
  refine '((q _ (closed_complement T v),s B V r),_).
  intros y w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (p y)). intros [x z].
  apply (e x). refine '(_, _).
  - apply (dne (U x)). intro n. apply w.1. apply ptr. exact {| Fiber.point := (x,n); Fiber.eq := z |}.
  - apply (dne (V x)). intro n. apply w.2. apply ptr. exact {| Fiber.point := (x,n); Fiber.eq := z |}.
Defined.

Definition normal_closed_subspace {X} {T : Topology X} (h : normal T) {A : Subset X}
  (a : closed T A) : normal (subspace T A).
Proof.
  pose (inc := @Sig.pr1 X (λ x ↦ HProp.carrier (A x))).
  pose (C := λ B ↦ A ∩ relative_extension A B).
  assert (k : ∏ B, closed (subspace T A) B → closed T (C B)).
  { intros B b. apply (closed_in_closed_subspace (U := relative_extension A B) a).
    exact (transport (λ V ↦ HProp.carrier (closed (subspace T A) V)) (extension_trace A B)⁻¹%_eq b). }
  intros B D b r d.
  assert (m : disjoint (C B) (C D)).
  { intros x w. exact (d (x,w.1.1) (w.1.2 w.1.1,w.2.2 w.1.1)). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ _ (k _ b) (k _ r) m)).
  intros [U [V [[u l] [[v t] e]]]]. pose (c := induced_continuous T inc).
  apply ptr. refine '(@Sig.pair _ _ (preimage inc U) _). refine '(@Sig.pair _ _ (preimage inc V) _).
  refine '((c _ u,_),_).
  - intros z w. exact (l _ (z.2,mem_eq (extension_trace A B)⁻¹%_eq z w)).
  - refine '((c _ v,_),λ z ↦ e (inc z)).
    intros z w. exact (t _ (z.2,mem_eq (extension_trace A D)⁻¹%_eq z w)).
Defined.
