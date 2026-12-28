(** * Locally finite families and refinements *)
From HoTTM.Mathematics.Topology Require Export Compactifications.
Local Open Scope subset_scope.

Definition locally_finite_refinement {X J} (T : Topology X) (B : J → Subset X) :=
  PropTrunc (∑ I, ∑ C : I → Subset X, open_cover T C × (locally_finite T C × refines_cover C B)).
Definition paracompact {X} (T : Topology X) :=
  hausdorff T × (∏ J (B : J → Subset X), open_cover T B → locally_finite_refinement T B).
Definition countably_paracompact {X} (T : Topology X) :=
  ∏ B : ℕ → Subset X, open_cover T B → locally_finite_refinement T B.
Definition binormal {X} (T : Topology X) := normal T × countably_paracompact T.
Definition star {X J} (B : J → Subset X) (A : Subset X) : Subset X :=
  λ x ↦ exists_merely (λ i ↦ meets A (B i) × B i x).
Definition star_refinement {X I J} (B : I → Subset X) (C : J → Subset X) :=
  refines_cover (λ i ↦ star B (B i)) C.
Definition barycentric_refinement {X I J} (B : I → Subset X) (C : J → Subset X) :=
  refines_cover (λ x y ↦ exists_merely (λ i ↦ B i x × B i y)) C.

Definition finite_neighborhoods {X J} {T : Topology X} {x : X} (B : J → Subset X)
  (h : ∏ j, neighborhood T x (B j)) (m : FiniteMeet J) : neighborhood T x (finite_meet B m).
Proof.
  elim m using FiniteMeet_rect.
  - exact (open_neighborhood T (open_full T) One.pt).
  - exact h.
  - intros i p j q. exact (neighborhood_meet T p q).
Defined.

Definition finite_member {X J} (B : J → Subset X) (m : FiniteMeet J) (j : J)
  (e : finite_join (λ i k ↦ merely (k = i)) m j) : finite_meet B m ⊆ B j.
Proof.
  revert e. elim m using FiniteMeet_rect.
  - exact (initial_to _).
  - intros i a. refine '(PropTrunc_rec (HProp.witness (B i ⊆ B j)) _ a).
    intro p. exact (mem_eq (ap B p⁻¹%_eq)).
  - intros l s r t w. refine '(PropTrunc_rec (HProp.witness (finite_meet B (meet_pair l r) ⊆ B j)) _ w).
    intros [a|b]. exact (λ y c ↦ s a y c.1). exact (λ y c ↦ t b y c.2).
Defined.

(** A single finite set of indices controls the family near x. *)
Definition locally_finite_closure {X J} {T : Topology X} {B : J → Subset X}
  (h : locally_finite T B) : closure T (indexed_union B) = indexed_union (λ j ↦ closure T (B j)).
Proof.
  apply subset_ext.
  - intros x c. apply (dne (indexed_union (λ j ↦ closure T (B j)) x)). intro n.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h x)). intros [U [u f]].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ f). intros [m s].
    pose (D := λ j ↦ complement (B j)).
    assert (v : ∏ j, neighborhood T x (D j)).
    { intro j. apply (exterior_of_not_closure (A := B j)). intro a. apply n. apply ptr.
      exact (@Sig.pair _ _ j a). }
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((closure_meets T _ x).1 c _
      (neighborhood_meet T u (finite_neighborhoods D v m)))). intros [y [[a b] w]].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [j e].
    assert (p : meets U (B j)). { apply ptr. exact (@Sig.pair _ _ y (a,e)). }
    exact (finite_member D m j (s j p) y b e).
  - exact (union_least _ _ (λ j ↦ closure_monotone T (union_intro B j))).
Defined.

Definition locally_finite_closed {X J} {T : Topology X} {B : J → Subset X}
  (h : locally_finite T B) (c : ∏ j, closed T (B j)) : closed T (indexed_union B).
Proof.
  apply ((closure_fixed _ _).2). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (mem_eq (locally_finite_closure h) x a)). intros [j t].
  exact (union_intro B j x (closure_of_closed (c j) x t)).
Defined.

Definition locally_finite_restrict {X J} {T : Topology X} {B C : J → Subset X}
  (h : locally_finite T B) (s : ∏ j, C j ⊆ B j) : locally_finite T C.
Proof.
  intro x. refine '(PropTrunc_rec prop_trunc_is_prop _ (h x)). intros [U [u f]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ f). intros [m t].
  apply ptr. refine '(@Sig.pair _ _ U _). refine '(u,_). apply ptr. refine '(@Sig.pair _ _ m _).
  intros j a. apply (t j). refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [y w].
  apply ptr. exact (@Sig.pair _ _ y (w.1,s j _ w.2)).
Defined.

(** Separate B from A whenever each point of B has an open neighborhood
    whose closure misses A. The same argument gives regularity and normality. *)
Definition paracompact_separate {X} {T : Topology X} (h : paracompact T) {A B : Subset X}
  (b : closed T B)
  (l : ∏ x, B x → exists_merely (λ G : Subset X ↦ is_open T G × (G x × disjoint A (closure T G)))) :
  separated_opens T A B.
Proof.
  pose (J := ∑ G, is_open T G × (((G ⊆ complement B) + disjoint A (closure T G)))).
  pose (D := λ i : J ↦ i.1).
  assert (k : cover D).
  { intro x. elim (lem (B x)) using Sum.Sum_rect.
    - intro a. refine '(PropTrunc_rec prop_trunc_is_prop _ (l x a)). intros [G [g [u s]]].
      apply ptr. exact (@Sig.pair _ _ (G,(g,Sum.inr s)) u).
    - intro a. apply ptr. exact (@Sig.pair _ _ (complement B,(b,Sum.inl (subset_refl _))) a). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h.2 J D ((λ i ↦ i.2.1),k))). intros [I [C [[o c] [f r]]]].
  pose (E := λ i y ↦ and (C i y) (meets B (C i))).
  pose (V := indexed_union E).
  assert (v : is_open T V).
  { apply (open_union T E). intro i. apply (open_local T). intros y w.
    exact (local_intro (U := E i) (o i) w.1 (λ z p ↦ (p,w.2))). }
  assert (s : B ⊆ V).
  { intros y a. refine '(PropTrunc_rec prop_trunc_is_prop _ (c y)). intros [i u].
    apply ptr. refine '(@Sig.pair _ _ i _). refine '(u,_). apply ptr. exact (@Sig.pair _ _ y (a,u)). }
  pose (p := locally_finite_restrict (C := E) f (λ _ _ w ↦ w.1)).
  pose (L := classical_interiors T). pose (U := small_interior L (complement V)).
  apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _).
  refine '((interior_open L _,_),((v,s),_)).
  - intros x a. apply ((interior_spec L _ _).2). apply (exterior_of_not_closure (A := V)). intro t.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (mem_eq (locally_finite_closure p) x t)). intros [i e].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (r i)). intros [[G [g [d|d]]] z].
    + refine '(e empty (closed_empty T) _). intros y w.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ w.2). intros [q [m n]]. exact (d q (z q n) m).
    + exact (d x (a,closure_monotone T (A := E i) (B := G) (λ y w ↦ z y w.1) x e)).
  - intros x w. exact (small_interior_below L (complement V) x w.1 w.2).
Defined.

Definition paracompact_regular {X} (s : is_set X) {T : Topology X} (h : paracompact T) : regular T.
Proof.
  intros B b x n.
  assert (k : separated_opens T (singleton s x) B).
  { apply (paracompact_separate h b). intros y a.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h.1 y x (λ e ↦ n (transport (λ z ↦ HProp.carrier (B z)) e a)))).
    intros [G [V [[g u] [[v t] d]]]]. apply ptr. refine '(@Sig.pair _ _ G _). refine '(g,(u,_)).
    intros z w. exact (w.2 _ (closed_complement T v) (λ r q e ↦ d r (q,e))
      (transport (λ r ↦ HProp.carrier (V r)) w.1⁻¹%_eq t)). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ k). intros [U [V [[u e] r]]].
  apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _). exact ((u,e x (refl _)),r).
Defined.

Definition paracompact_normal {X} (s : is_set X) {T : Topology X} (h : paracompact T) : normal T.
Proof.
  intros A B a b d. apply (paracompact_separate h b). intros x u.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_shrink T).1 (paracompact_regular s h) _ a x (λ t ↦ d x (t,u)))).
  intros [G [g [v r]]]. apply ptr. refine '(@Sig.pair _ _ G _). refine '(g,(v,_)).
  intros y w. exact (r y w.2 w.1).
Defined.
