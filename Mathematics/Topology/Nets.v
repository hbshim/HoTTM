(** * Directed sets, nets and subnets *)
From HoTTM.Mathematics.Topology Require Export Filters.
Local Open Scope subset_scope.

(** As in [Filter], inclusion of cumulative instances would require
    rechecking the variance of the truncated directedness witness. *)
Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive Direction (J : Type) :=
  le : J → J → HProp;
  reflexive : ∏ i, le i i;
  transitive : ∏ i j k, le i j → le j k → le i k;
  nonempty : PropTrunc J;
  directed : ∏ i j, exists_merely (λ k ↦ le i k × le j k).
Local Set Polymorphic Inductive Cumulativity.
Export Direction (Direction(..)).
Arguments Direction.le {J} _ _ _.
Arguments Direction.reflexive {J} _ _.
Arguments Direction.transitive {J} _ {i j k} _ _.
Arguments Direction.nonempty {J} _.
Arguments Direction.directed {J} _ _ _.
Notation later := Direction.le (only parsing).

Definition eventually {J X} (D : Direction J) (p : J → X) (A : Subset X) :=
  exists_merely (λ i ↦ ∏ j, later D i j → A (p j)).
Definition frequently {J X} (D : Direction J) (p : J → X) (A : Subset X) :=
  ∏ i, exists_merely (λ j ↦ later D i j × A (p j)).

Definition tail_filter {J X} (D : Direction J) (p : J → X) : Filter X.
Proof.
  refine 'Filter.literal {| member := eventually D p; whole := _; upward := _; inter := _; proper := _ |}.
  - refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.nonempty D)). intro i.
    apply ptr. refine '(@Sig.pair _ _ i _). exact (λ _ _ ↦ One.pt).
  - intros U V s h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
    apply ptr. refine '(@Sig.pair _ _ i _). exact (λ j e ↦ s _ (a j e)).
  - intros U V h k. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
    refine '(PropTrunc_rec prop_trunc_is_prop _ k). intros [j b].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.directed D i j)). intros [r [l m]].
    apply ptr. refine '(@Sig.pair _ _ r _). intros t e.
    exact (a t (Direction.transitive D l e),b t (Direction.transitive D m e)).
  - intros U h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [i a].
    apply ptr. exact (@Sig.pair _ _ (p i) (a i (Direction.reflexive D i))).
Defined.

Definition net_limit {J X} (T : Topology X) (D : Direction J) (p : J → X) (x : X) :=
  filter_limit T (tail_filter D p) x.
Definition net_cluster {J X} (T : Topology X) (D : Direction J) (p : J → X) (x : X) :=
  ∏ U, neighborhood T x U → frequently D p U.
Definition ultranet {J X} (D : Direction J) (p : J → X) := ultrafilter (tail_filter D p).
Definition map_ultranet {J X Y} {D : Direction J} {p : J → X} (f : X → Y) (u : ultranet D p) :
  ultranet D (f ∘ p) := map_ultra f u.

Definition net_cluster_filter {J X} (T : Topology X) (D : Direction J) (p : J → X) (x : X) :
  net_cluster T D p x ↔ filter_cluster T (tail_filter D p) x.
Proof.
  refine '(_, _).
  - intros h U u V v. refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [i a].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u i)). intros [j [r b]].
    apply ptr. exact (@Sig.pair _ _ (p j) (b,a j r)).
  - intros h U u i. pose (A := direct_image p (later D i)).
    assert (t : eventually D p A).
    { apply ptr. refine '(@Sig.pair _ _ i _). exact (image_intro p _). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u A t)). intros [y [b a]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [[j r] e].
    apply ptr. exact (@Sig.pair _ _ j (r,transport (λ z ↦ HProp.carrier (U z)) e⁻¹%_eq b)).
Defined.

Definition net_limit_cluster {J X} {T : Topology X} {D : Direction J} {p : J → X} {x}
  (h : net_limit T D p x) : net_cluster T D p x :=
  (net_cluster_filter T D p x).2 (filter_limit_cluster h).

Definition subnet {J K} (D : Direction J) (E : Direction K) (f : K → J) :=
  (∏ i j, later E i j → later D (f i) (f j)) ×
  (∏ i, exists_merely (λ j ↦ later D i (f j))).

Definition subnet_limit {J K X} {T : Topology X} {D : Direction J} {E : Direction K}
  {f : K → J} (s : subnet D E f) {p : J → X} {x} (h : net_limit T D p x) :
  net_limit T E (p ∘ f) x.
Proof.
  intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u)). intros [i a].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (s.2 i)). intros [j b].
  apply ptr. refine '(@Sig.pair _ _ j _). exact (λ k e ↦ a _ (Direction.transitive D b (s.1 _ _ e))).
Defined.

Definition subnet_cluster {J K X} {T : Topology X} {D : Direction J} {E : Direction K}
  {f : K → J} (s : subnet D E f) (p : J → X) {x} (h : net_cluster T E (p ∘ f) x) :
  net_cluster T D p x.
Proof.
  intros U u i. refine '(PropTrunc_rec prop_trunc_is_prop _ (s.2 i)). intros [j b].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u j)). intros [k [e a]].
  apply ptr. exact (@Sig.pair _ _ (f k) (Direction.transitive D b (s.1 _ _ e),a)).
Defined.

(** Keep every visit to every neighborhood. Refining a visit increases
    its index and shrinks the neighborhood, so the projection is monotone. *)
Section Visits.
  Context {J X : Type} {T : Topology X} {D : Direction J} {p : J → X} {x : X}
    (h : net_cluster T D p x).
  Definition visit := ∑ i, ∑ U, neighborhood T x U × U (p i).
  Definition visit_index (a : visit) : J := a.1.

  Definition visit_direction : Direction visit.
  Proof.
    refine 'Direction.literal {| le := λ a b ↦ and (later D a.1 b.1) (b.2.1 ⊆ a.2.1);
      reflexive := λ a ↦ (Direction.reflexive D _,subset_refl _);
      transitive := λ a b c e r ↦ (Direction.transitive D e.1 r.1,λ y u ↦ e.2 y (r.2 y u));
      nonempty := _; directed := _ |}.
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.nonempty D)). intro i.
      exact (ptr (i,(full,(open_neighborhood T (open_full T) One.pt,One.pt)))).
    - intros [i [U [u a]]] [j [V [v b]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.directed D i j)). intros [k [l r]].
      pose (n := neighborhood_meet T u v).
      refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ n k)). intros [t [e w]].
      apply ptr. refine '(@Sig.pair _ _ (t,(U ∩ V,(n,w))) _).
      exact ((Direction.transitive D l e,λ _ z ↦ z.1),(Direction.transitive D r e,λ _ z ↦ z.2)).
  Defined.

  Definition visit_subnet : subnet D visit_direction visit_index.
  Proof.
    refine '(_, _).
    - intros i j e. exact e.1.
    - intro i. apply ptr.
      refine '(@Sig.pair _ _ (i,(full,(open_neighborhood T (open_full T) One.pt,One.pt))) _).
      exact (Direction.reflexive D i).
  Defined.

  Definition visit_limit : net_limit T visit_direction (p ∘ visit_index) x.
  Proof.
    intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.nonempty D)). intro i.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u i)). intros [j [e a]].
    apply ptr. refine '(@Sig.pair _ _ (j,(U,(u,a))) _). intros t r. exact (r.2 _ t.2.2.2).
  Defined.
End Visits.

Section Based.
  Context {X : Type} (F : Filter X).
  Definition sample := ∑ y, ∑ U, belongs F U × U y.
  Definition sampled (a : sample) : X := a.1.
  Definition sample_direction : Direction sample.
  Proof.
    refine 'Direction.literal {| le := λ a b : sample ↦ b.2.1 ⊆ a.2.1;
      reflexive := λ _ ↦ subset_refl _;
      transitive := λ _ _ _ s t y b ↦ s y (t y b); nonempty := _; directed := _ |}.
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F (Filter.whole F))). intros [y a].
      exact (ptr (y,(full,(Filter.whole F,a)))).
    - intros [x [U [u a]]] [y [V [v b]]]. pose (t := Filter.inter F u v).
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F t)). intros [z e].
      apply ptr. refine '(@Sig.pair _ _ (z,(U ∩ V,(t,e))) _). exact (λ _ w ↦ w.1,λ _ w ↦ w.2).
  Defined.

  Definition sampled_eventually (U : Subset X) :
    belongs F U ↔ eventually sample_direction sampled U.
  Proof.
    refine '(_, _).
    - intro u. refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F u)). intros [y a].
      apply ptr. refine '(@Sig.pair _ _ (y,(U,(u,a))) _). intros t s. exact (s _ t.2.2.2).
    - intro w. refine '(PropTrunc_rec (HProp.witness (belongs F U)) _ w). intros [[y [V [v b]]] t].
      refine '(Filter.upward F _ v). intros z a. exact (t (z,(V,(v,a))) (subset_refl V)).
  Defined.

  Definition sampled_limit (T : Topology X) (x : X) :
    filter_limit T F x ↔ net_limit T sample_direction sampled x.
  Proof. refine '(_, _). intros h U u. exact ((sampled_eventually U).1 (h U u)).
    intros h U u. exact ((sampled_eventually U).2 (h U u)). Defined.

  Definition sampled_cluster (T : Topology X) (x : X) :
    filter_cluster T F x ↔ net_cluster T sample_direction sampled x.
  Proof.
    refine '(_, _).
    - intros h U u [x0 [V [v a]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u V v)). intros [y b].
      apply ptr. refine '(@Sig.pair _ _ (y,(V,(v,b.2))) _). exact (subset_refl V,b.1).
    - intros h U u V v. refine '(PropTrunc_rec prop_trunc_is_prop _ (Filter.proper F v)). intros [y b].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u (y,(V,(v,b))))). intros [t [s a]].
      apply ptr. exact (@Sig.pair _ _ t.1 (a,s _ t.2.2.2)).
  Defined.
End Based.

(** @math [7.3.20] Continuity at a point amounts to preserving convergence of nets to it. *)
Definition net_continuity {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X) :
  continuous_at T S f x ↔ (∏ J (D : Direction J) p, net_limit T D p x → net_limit S D (f ∘ p) (f x)).
Proof.
  refine '(_, _).
  - intros c J D p h V v. exact (h _ (c V v)).
  - intros h V v. pose (N := neighborhood_filter T x).
    exact ((sampled_eventually N (preimage f V)).2 (h _ _ _
      ((sampled_limit N T x).1 (λ U u ↦ u)) V v)).
Defined.

Definition net_product_limit {J K} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (D : Direction K) (p : K → ∏ j, Y j) (x : ∏ j, Y j) :
  net_limit (product_topology S) D p x ↔ (∏ j, net_limit (S j) D (λ k ↦ p k j) (x j)) :=
  filter_product_limit S (tail_filter D p) x.

Definition cluster_in_closure {J X} {T : Topology X} {D : Direction J} {p : J → X} {x}
  (h : net_cluster T D p x) {A : Subset X} (a : ∏ i, A (p i)) : closure T A x.
Proof.
  apply ((closure_meets T A x).2). intros U u.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.nonempty D)). intro i.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u i)). intros [j [e b]].
  apply ptr. exact (@Sig.pair _ _ (p j) (b,a j)).
Defined.

Section Approaching.
  Context {X : Type} {T : Topology X} {A : Subset X} {x} (h : closure T A x).
  Definition approach := ∑ U, neighborhood T x U × (∑ y, U y × A y).
  Definition approach_point (a : approach) := a.2.2.1.
  Definition approach_direction : Direction approach.
  Proof.
    refine 'Direction.literal {| le := λ a b : approach ↦ b.1 ⊆ a.1; reflexive := λ _ ↦ subset_refl _;
      transitive := λ _ _ _ s t y b ↦ s y (t y b); nonempty := _; directed := _ |}.
    - pose (n := open_neighborhood T (open_full T) (x := x) One.pt).
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((closure_meets T A x).1 h full n)). intro w.
      exact (ptr (full,(n,w))).
    - intros [U [u a]] [V [v b]]. pose (n := neighborhood_meet T u v).
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((closure_meets T A x).1 h _ n)). intro w.
      apply ptr. refine '(@Sig.pair _ _ (U ∩ V,(n,w)) _). exact (λ _ z ↦ z.1,λ _ z ↦ z.2).
  Defined.
  Definition approach_limit : net_limit T approach_direction approach_point x.
  Proof.
    intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ ((closure_meets T A x).1 h U u)). intro w.
    apply ptr. refine '(@Sig.pair _ _ (U,(u,w)) _). intros i s. exact (s _ i.2.2.2.1).
  Defined.
End Approaching.

Definition closure_net {X} (T : Topology X) (A : Subset X) (x : X) :
  closure T A x ↔ PropTrunc (∑ J, ∑ D : Direction J, ∑ p : J → X, (∏ i, A (p i)) × net_limit T D p x).
Proof.
  refine '(_, _).
  - intro h. apply ptr. refine '(@Sig.pair _ _ (@approach X T A x) _). refine '(@Sig.pair _ _ (approach_direction h) _).
    refine '(@Sig.pair _ _ (@approach_point X T A x) _). refine '(_, _).
    + exact (λ i ↦ i.2.2.2.2).
    + exact (approach_limit h).
  - intro w. refine '(PropTrunc_rec (HProp.witness (closure T A x)) _ w). intros [J [D [p [a l]]]].
    exact (cluster_in_closure (net_limit_cluster l) (A := A) a).
Defined.
