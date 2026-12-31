(** * Filters and convergence *)
From HoTTM.Mathematics.Topology Require Export Subspaces.
Local Open Scope subset_scope.

Definition inhabited {X} (A : Subset X) := exists_merely (λ x ↦ A x).
Definition meets {X} (A B : Subset X) := inhabited (A ∩ B).

Definition closure_meets {X} (T : Topology X) (A : Subset X) (x : X) :
  closure T A x ↔ (∏ U, neighborhood T x U → meets U A).
Proof.
  pose (criterion := closure_neighborhood T A x).
  refine '(_, _).
  - intros h U u. apply (dne (meets U A)). intro n.
    apply (criterion.1 h U u).
    intros y w. apply n. apply ptr. exact (@Sig.pair _ _ y w).
  - intro h. apply (criterion.2). intros U u dis.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h U u)). intros [y w]. exact (dis y w).
Defined.

Local Unset Polymorphic Inductive Cumulativity.
Structure Filter (X : Type) :=
  member : Subset X → HProp;
  whole : member full;
  upward : ∏ U V, (U ⊆ V) → member U → member V;
  inter : ∏ U V, member U → member V → member (U ∩ V);
  proper : ∏ U, member U → inhabited U.
Local Set Polymorphic Inductive Cumulativity.
Export Filter (Filter(..)).
Arguments Filter.member {X} _ _.
Arguments Filter.whole {X} _.
Arguments Filter.upward {X} _ {U V} _ _.
Arguments Filter.inter {X} _ {U V} _ _.
Arguments Filter.proper {X} _ {U} _.
Notation belongs := Filter.member (only parsing).

Definition finer {X} (F G : Filter X) := ∏ U, belongs F U → belongs G U.
Definition filter_limit {X} (T : Topology X) (F : Filter X) (x : X) :=
  ∏ U, neighborhood T x U → belongs F U.
Definition filter_cluster {X} (T : Topology X) (F : Filter X) (x : X) :=
  ∏ U, neighborhood T x U → ∏ V, belongs F V → meets U V.

Definition filter_limit_cluster {X} {T : Topology X} {F : Filter X} {x}
  (h : filter_limit T F x) : filter_cluster T F x :=
  λ U u V v ↦ Filter.proper F (Filter.inter F (h U u) v).

Definition neighborhood_filter {X} (T : Topology X) (x : X) : Filter X.
Proof.
  refine 'Filter.literal {| member := neighborhood T x; whole := open_neighborhood T (open_full T) One.pt;
    upward := λ _ _ s ↦ neighborhood_upward s; inter := λ _ _ ↦ neighborhood_meet T; proper := _ |}.
  intros U n. apply ptr. exact (@Sig.pair _ _ x (neighborhood_point n)).
Defined.

Definition principal_filter {X} (A : Subset X) (a : inhabited A) : Filter X.
Proof.
  refine 'Filter.literal {| member := λ U ↦ A ⊆ U; whole := λ _ _ ↦ One.pt;
    upward := λ _ _ s h x b ↦ s x (h x b); inter := λ _ _ h k x b ↦ (h x b,k x b); proper := _ |}.
  intros U s. refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [x b].
  apply ptr. exact (@Sig.pair _ _ x (s x b)).
Defined.

Definition map_filter {X Y} (f : X → Y) (F : Filter X) : Filter Y.
Proof.
  refine 'Filter.literal {| member := λ U ↦ belongs F (preimage f U); whole := Filter.whole F;
    upward := λ U V s ↦ Filter.upward F (U := preimage f U) (V := preimage f V) (λ x ↦ s (f x));
    inter := λ _ _ ↦ Filter.inter F; proper := _ |}.
  intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F u)). intros [x a].
  apply ptr. exact (@Sig.pair _ _ (f x) a).
Defined.

(** @math [7.3.10] Test continuity at a point with convergent filters. *)
Definition filter_continuity {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X) :
  continuous_at T S f x ↔ (∏ F, filter_limit T F x → filter_limit S (map_filter f F) (f x)).
Proof.
  refine '(_, _).
  - intros c F h V v. exact (h _ (c V v)).
  - intro h. exact (h (neighborhood_filter T x) (λ U u ↦ u)).
Defined.

Section Base.
  Context {X J : Type} (B : J → Subset X) (j0 : PropTrunc J)
    (inh : ∏ i, inhabited (B i))
    (refines : ∏ i j, exists_merely (λ k ↦ B k ⊆ B i ∩ B j)).

  Definition generated_filter : Filter X.
  Proof.
    refine 'Filter.literal {| member := λ U ↦ exists_merely (λ i ↦ B i ⊆ U);
      whole := _; upward := _; inter := _; proper := _ |}.
    - refine '(PropTrunc_rec prop_trunc_is_prop _ j0). intro i.
      apply ptr. refine '(@Sig.pair _ _ i _). exact (λ _ _ ↦ One.pt).
    - intros U V s h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
      apply ptr. refine '(@Sig.pair _ _ i _). exact (λ x b ↦ s x (a x b)).
    - intros U V h k. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
      refine '(PropTrunc_rec prop_trunc_is_prop _ k). intros [j b].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (refines i j)). intros [r t].
      apply ptr. refine '(@Sig.pair _ _ r _). exact (λ x d ↦ (a x (t x d).1,b x (t x d).2)).
    - intros U h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (inh i)). intros [x d].
      apply ptr. exact (@Sig.pair _ _ x (a x d)).
  Defined.

  Definition filter_generator (i : J) : belongs generated_filter (B i) :=
    ptr (@Sig.pair _ (λ j ↦ HProp.carrier (B j ⊆ B i)) i (subset_refl _)).
End Base.

Section Common.
  Context {X : Type} (F G : Filter X) (compatible : ∏ U, belongs F U → ∏ V, belongs G V → meets U V).
  Let index := (∑ U, belongs F U) × (∑ V, belongs G V).
  Let base (i : index) := i.1.1 ∩ i.2.1.

  Definition common_filter : Filter X.
  Proof.
    refine '(generated_filter base (ptr ((full,Filter.whole F),(full,Filter.whole G)))
      (λ i ↦ compatible _ i.1.2 _ i.2.2) _).
    intros [[U u] [V v]] [[P p] [Q q]]. apply ptr.
    refine '(@Sig.pair _ _ ((U ∩ P,Filter.inter F u p),(V ∩ Q,Filter.inter G v q)) _).
    intros x a. exact ((a.1.1,a.2.1),(a.1.2,a.2.2)).
  Defined.

  Definition common_left : finer F common_filter.
  Proof.
    intros U u. apply ptr. refine '(@Sig.pair _ _ ((U,u),(full,Filter.whole G)) _).
    exact (λ _ w ↦ w.1).
  Defined.
  Definition common_right : finer G common_filter.
  Proof.
    intros V v. apply ptr. refine '(@Sig.pair _ _ ((full,Filter.whole F),(V,v)) _).
    exact (λ _ w ↦ w.2).
  Defined.
End Common.

Definition filter_cluster_iff {X} (T : Topology X) (F : Filter X) (x : X) :
  filter_cluster T F x ↔ exists_merely (λ G ↦ finer F G × filter_limit T G x).
Proof.
  refine '(_, _).
  - intro h. pose (N := neighborhood_filter T x). apply ptr.
    exact (@Sig.pair _ _ (common_filter N F h) (common_right N F h,common_left N F h)).
  - intros w U u V v. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [G [a b]].
    exact (Filter.proper G (Filter.inter G (b U u) (a V v))).
Defined.

Definition closure_filter {X} (T : Topology X) (A : Subset X) (x : X) :
  closure T A x ↔ exists_merely (λ F ↦ belongs F A × filter_limit T F x).
Proof.
  refine '(_, _).
  - intro c. pose (h := (closure_meets T A x).1 c).
    assert (a : inhabited A).
    { refine '(PropTrunc_rec prop_trunc_is_prop _ (h full (open_neighborhood T (open_full T) One.pt))).
      intros [y w]. apply ptr. exact (@Sig.pair _ _ y w.2). }
    pose (P := principal_filter A a).
    assert (k : filter_cluster T P x).
    { intros U u V v. refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u)). intros [y w].
      apply ptr. exact (@Sig.pair _ _ y (w.1,v y w.2)). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((filter_cluster_iff T P x).1 k)). intros [F [s l]].
    apply ptr. exact (@Sig.pair _ _ F (s A (subset_refl _),l)).
  - intro h. apply ((closure_meets T A x).2). intros U u.
    refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [F [a l]].
    exact (Filter.proper F (Filter.inter F (l U u) a)).
Defined.

Definition filter_generated_limit {X J} (B : J → Subset X) (F : Filter X) (x : X) :
  filter_limit (generated_topology B) F x ↔ (∏ i, B i x → belongs F (B i)).
Proof.
  refine '((λ (h : filter_limit (generated_topology B) F x) i a ↦ h (B i) (open_neighborhood _ (generator_open B i) a)), _).
  intros h U n. refine '(PropTrunc_rec (HProp.witness (belongs F U)) _
    ((basis_neighborhood (subbasis_generated B) x U).1 n)). intros [m [a s]].
  apply (Filter.upward F s). clear s. revert a. elim m using FiniteMeet_rect.
  - intros _. exact (Filter.whole F).
  - exact h.
  - intros i p j q w. exact (Filter.inter F (p w.1) (q w.2)).
Defined.

Definition filter_initial_limit {X J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (f : ∏ j, X → Y j) (F : Filter X) (x : X) :
  filter_limit (initial_topology S f) F x ↔ (∏ j, filter_limit (S j) (map_filter (f j) F) (f j x)).
Proof.
  refine '(_, _).
  - intros h j. exact ((filter_continuity _ _ _ x).1
      ((continuity_at_points _ _ _).1 (initial_maps_continuous S f j) x) F h).
  - intro h. apply ((filter_generated_limit _ _ _).2). intros [j [U u]] a.
    exact (h j U (open_neighborhood (S j) u a)).
Defined.

Definition filter_product_limit {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (F : Filter (∏ j, Y j)) (x : ∏ j, Y j) :
  filter_limit (product_topology S) F x ↔
    (∏ j, filter_limit (S j) (map_filter (λ y ↦ y j) F) (x j)) :=
  filter_initial_limit S (λ j y ↦ y j) F x.

(** The alternatives are disjoint since the filter is proper. *)
(** @math [7.4.90] For every subset choose membership of it or its complement. *)
Definition ultrafilter {X} (F : Filter X) := ∏ U, belongs F U + belongs F (complement U).

Definition ultra_maximal {X} {F : Filter X} (ultra : ultrafilter F) (G : Filter X)
  (s : finer F G) : finer G F.
Proof.
  intros U u. elim (ultra U) using Sum.Sum_rect.
  - exact (id _).
  - intro n. refine '(PropTrunc_rec (HProp.witness (belongs F U)) _
      (Filter.proper G (Filter.inter G u (s _ n)))). intros [x w]. exact (initial_to _ (w.2 w.1)).
Defined.

Definition maximal_ultra {X} (F : Filter X)
  (maximal : ∏ G, finer F G → finer G F) : ultrafilter F.
Proof.
  intro U. elim (lem (belongs F (complement U))) using Sum.Sum_rect.
  - exact Sum.inr.
  - intro n. apply Sum.inl.
    assert (h : ∏ V, belongs F V → meets V U).
    { intros V v. apply (dne (meets V U)). intro k. apply n.
      refine '(Filter.upward F (V := complement U) _ v). intros y b u. apply k.
      apply ptr. exact (@Sig.pair _ _ y (b,u)). }
    assert (a : inhabited U).
    { refine '(PropTrunc_rec prop_trunc_is_prop _ (h full (Filter.whole F))). intros [x t].
      apply ptr. exact (@Sig.pair _ _ x t.2). }
    pose (P := principal_filter U a).
    assert (k : ∏ V, belongs F V → ∏ W, belongs P W → meets V W).
    { intros V v W w. refine '(PropTrunc_rec prop_trunc_is_prop _ (h V v)). intros [y d].
      apply ptr. exact (@Sig.pair _ _ y (d.1,w y d.2)). }
    exact (maximal _ (common_left F P k) U (common_right F P k U (subset_refl _))).
Defined.

Definition map_ultra {X Y} (f : X → Y) {F : Filter X} (u : ultrafilter F) :
  ultrafilter (map_filter f F) := λ V ↦ u (preimage f V).

(** @math [7.4.100] A cluster point of an ultrafilter is a limit. *)
Definition ultra_cluster_limit {X} {T : Topology X} {F : Filter X} (u : ultrafilter F)
  {x} (c : filter_cluster T F x) : filter_limit T F x.
Proof.
  intros U v. elim (u U) using Sum.Sum_rect.
  - exact (id _).
  - intro n. refine '(PropTrunc_rec (HProp.witness (belongs F U)) _ (c U v _ n)).
    intros [y w]. exact (initial_to _ (w.2 w.1)).
Defined.
