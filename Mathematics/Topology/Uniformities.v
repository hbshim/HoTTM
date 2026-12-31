(** * Entourages and uniform topology *)
From HoTTM.Mathematics.Topology Require Export Paracompactness.
Local Open Scope subset_scope.

Definition converse {X} (E : Subset (X × X)) : Subset (X × X) := λ p ↦ E (p.2,p.1).
Definition ball {X} (E : Subset (X × X)) (x : X) : Subset X := λ y ↦ E (x,y).
Definition twice_below {X} (D E : Subset (X × X)) :=
  ∏ x y z, D (x,y) → D (y,z) → E (x,z).
Definition pair_map {X Y} (f : X → Y) (p : X × X) := (f p.1,f p.2).

(** Diagonal inclusion supplies properness as soon as X has a point.
    Keeping this axiom separate also permits the empty uniform subspace. *)
Local Unset Polymorphic Inductive Cumulativity.
(* The square axiom quantifies over entourages. Use its witness
   universe j also for the inclusion required by upward closure. *)
Structure Uniformity@{x p b j h | x <= j, p < j, b <= j, j < h} (X : Type@{x}) :=
  entourage : Subset@{x p} (X × X) → HProp@{b};
  whole : entourage full;
  upward : ∏ D E, included@{x p p j h} D E → entourage D → entourage E;
  inter : ∏ D E, entourage D → entourage E → entourage (D ∩ E);
  diagonal : ∏ D, entourage D → ∏ x, D (x,x);
  inverse : ∏ D, entourage D → entourage (converse D);
  square : ∏ D, entourage D →
    exists_merely@{j j j j h} (λ E ↦ product@{j} (entourage E) (twice_below E D)).
Local Set Polymorphic Inductive Cumulativity.
Export Uniformity (Uniformity(..)).
Arguments Uniformity.entourage {X} _ _.
Arguments Uniformity.whole {X} _.
Arguments Uniformity.upward {X} _ {D E} _ _.
Arguments Uniformity.inter {X} _ {D E} _ _.
Arguments Uniformity.diagonal {X} _ {D} _ _.
Arguments Uniformity.inverse {X} _ {D} _.
Arguments Uniformity.square {X} _ {D} _.
Notation entourage := Uniformity.entourage (only parsing).

Definition entourage_filter {X} (D : Uniformity X) (x : X) : Filter (X × X).
Proof.
  refine 'Filter.literal {| member := entourage D; whole := Uniformity.whole D;
    upward := λ _ _ ↦ Uniformity.upward D; inter := λ _ _ ↦ Uniformity.inter D; proper := _ |}.
  intros E e. apply ptr. exact (@Sig.pair _ _ (x,x) (Uniformity.diagonal D e x)).
Defined.

Definition symmetric_square {X} {D : Uniformity X} {E} (e : entourage D E) :
  exists_merely (λ F ↦ entourage D F × (twice_below F E × (∏ x y, F (x,y) → F (y,x)))).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D e)). intros [G [g r]].
  apply ptr. refine '(@Sig.pair _ _ (G ∩ converse G) _).
  refine '(Uniformity.inter D g (Uniformity.inverse D g),_). refine '(_, _).
  - intros x y z a b. exact (r x y z a.1 b.1).
  - intros x y a. exact (a.2,a.1).
Defined.

Section UniformTopology.
  Context {X : Type} (D : Uniformity X).
  Definition entourages := ∑ E, entourage D E.
  Definition balls (x : X) (i : entourages) := ball i.1 x.
  Local Definition center x i : balls x i x := Uniformity.diagonal D i.2 x.
  Local Definition cap x i j : basic_neighborhood (balls x) x (balls x i ∩ balls x j).
  Proof.
    refine '(basic_intro (balls x) (i.1 ∩ j.1,Uniformity.inter D i.2 j.2) _ _).
    - exact (center x i,center x j).
    - exact (λ _ ↦ id _).
  Defined.
  Local Definition smaller x i : PropTrunc (∑ j, ∏ y, balls x j y → basic_neighborhood (balls y) y (balls x i)).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D i.2)). intros [F [f r]].
    apply ptr. refine '(@Sig.pair _ _ (F,f) _). intros y a.
    exact (basic_intro (balls y) (F,f) (Uniformity.diagonal D f y) (λ z ↦ r x y z a)).
  Defined.
  Local Definition all_pairs (x : X) : PropTrunc entourages := ptr (full,Uniformity.whole D).

  (** @math [7.5.10] Take sections of entourages as neighborhoods. *)
  Definition uniform_topology := topology_of_local_base balls all_pairs center cap.

  Definition ball_base (x : X) : is_neighborhood_base uniform_topology x (balls x) :=
    local_base_recovered_with balls all_pairs center cap smaller
      (λ U y ↦ decided_truth (basic_neighborhood (balls y) y U) (lem _))
      (λ _ _ ↦ decided_truth_spec _ _) x.

  Definition ball_neighborhood {E} (e : entourage D E) (x : X) :
    neighborhood uniform_topology x (ball E x) := local_base_member (ball_base x) (E,e).

  Definition uniform_separated := ∏ x y, (∏ E, entourage D E → E (x,y)) → x = y.

  Definition uniform_hausdorff (s : is_set X) : uniform_separated ↔ hausdorff uniform_topology.
  Proof.
    refine '(_, _).
    - intros h x y n. apply (dne (separates uniform_topology x y)). intro k. apply n. apply (h x y).
      intros E e. refine '(PropTrunc_rec (HProp.witness (E (x,y))) _ (symmetric_square e)).
      intros [F [f [r t]]]. refine '(PropTrunc_rec (HProp.witness (E (x,y))) _ (ball_neighborhood f x)).
      intros [U [u [a l]]]. refine '(PropTrunc_rec (HProp.witness (E (x,y))) _ (ball_neighborhood f y)).
      intros [V [v [b m]]]. apply (dne (E (x,y))). intro q. apply k. apply ptr.
      refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _). refine '((u,a),((v,b),_)).
      intros z w. exact (q (r x z y (l z w.1) (t y z (m z w.2)))).
    - intros h x y w. apply (dne (singleton s y x)). intro n.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (hausdorff_t1 h x y n)). intros [U [u [a b]]].
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (u x a)). intros [[E e] [r t]]. exact (b (t y (w E e))).
  Defined.
End UniformTopology.

Definition uniformly_continuous {X Y} (D : Uniformity X) (E : Uniformity Y) (f : X → Y) :=
  ∏ V, entourage E V → entourage D (preimage (pair_map f) V).

Definition uniform_continuous {X Y} {D : Uniformity X} {E : Uniformity Y} {f : X → Y}
  (c : uniformly_continuous D E f) : continuous (uniform_topology D) (uniform_topology E) f.
Proof.
  intros U u x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (u (f x) a)).
  intros [[V v] [b s]]. exact (basic_intro (balls D x) (preimage (pair_map f) V,c V v)
    b (λ y ↦ s (f y))).
Defined.

Definition uniform_cover {X I} (D : Uniformity X) (B : I → Subset X) :=
  exists_merely (λ E ↦ entourage D E × refines_cover (ball E) B).

Definition uniform_cover_covers {X I} {D : Uniformity X} {B : I → Subset X}
  (h : uniform_cover D B) : cover B.
Proof.
  intro x. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [E [e t]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (t x)). intros [i s].
  exact (union_intro B i x (s x (Uniformity.diagonal D e x))).
Defined.

Definition ball_cover {X} {D : Uniformity X} {E} (e : entourage D E) : uniform_cover D (ball E).
Proof.
  apply ptr. refine '(@Sig.pair _ _ E _). refine '(e,_). intro x. apply ptr.
  refine '(@Sig.pair _ _ x _). exact (subset_refl _).
Defined.

Definition uniform_cover_test {X Y} (D : Uniformity X) (E : Uniformity Y) (f : X → Y) :
  uniformly_continuous D E f ↔
  (∏ J (B : J → Subset Y), uniform_cover E B → uniform_cover D (λ j ↦ preimage f (B j))).
Proof.
  refine '(_, _).
  - intros c J B w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [V [v s]].
    apply ptr. refine '(@Sig.pair _ _ (preimage (pair_map f) V) _). refine '(c V v,_).
    intro x. refine '(PropTrunc_rec prop_trunc_is_prop _ (s (f x))). intros [j t].
    apply ptr. refine '(@Sig.pair _ _ j _). exact (λ z ↦ t (f z)).
  - intros h V v. pose (P := entourage D (preimage (pair_map f) V)).
    refine '(PropTrunc_rec (HProp.witness P) _ (symmetric_square v)). intros [U [u [r t]]].
    refine '(PropTrunc_rec (HProp.witness P) _ (h _ _ (ball_cover u))). intros [G [g s]].
    refine '(Uniformity.upward D _ g). intros [x y] b.
    refine '(PropTrunc_rec (HProp.witness (V (f x,f y))) _ (s x)). intros [z a].
    exact (r _ z _ (t _ _ (a x (Uniformity.diagonal D g x))) (a y b)).
Defined.

(** Compactness makes a local entourage bound uniform. The index of a
    cover records both the open neighborhood and its working entourage. *)
(** @math [7.5.20] Compactness upgrades continuity to uniform continuity. *)
Definition compact_uniform_continuity {X Y} {D : Uniformity X} {E : Uniformity Y}
  (k : compact_space (uniform_topology D)) {f : X → Y}
  (c : continuous (uniform_topology D) (uniform_topology E) f) :
  uniformly_continuous D E f.
Proof.
  intros V v. pose (T := uniform_topology D).
  pose (P := entourage D (preimage (pair_map f) V)).
  refine '(PropTrunc_rec (HProp.witness P) _ (symmetric_square v)). intros [G [g [r t]]].
  pose (J := ∑ U, ∑ H, is_open T U × (entourage D H ×
    (∏ x, U x → ∏ y, H (x,y) → V (f x,f y)))).
  pose (B := λ i : J ↦ i.1). pose (W := λ i : J ↦ i.2.1).
  assert (a : covers full B).
  { intros x _. pose (n := (continuity_at_points _ _ _).1 c x _ (ball_neighborhood E g (f x))).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (((ball_base D x).2 _).1 n)).
    intros [[A u] [b s]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (Uniformity.square D u)).
    intros [H [h p]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (ball_neighborhood D h x)).
    intros [U [o [e l]]]. apply ptr. refine '(@Sig.pair _ _ (U,(H,(o,(h,_)))) e).
    intros y w z m. pose (b' := l y w).
    exact (r _ (f x) _ (t _ _ (s y (p _ y _ b' (Uniformity.diagonal D h y))))
      (s z (p _ y _ b' m))). }
  refine '(PropTrunc_rec (HProp.witness P) _ (k J B (λ i ↦ i.2.2.1) a)). intros [m u].
  assert (b : entourage D (finite_meet W m)).
  { clear u. elim m using FiniteMeet_rect.
    - exact (Uniformity.whole D).
    - exact (λ i ↦ i.2.2.2.1).
    - intros i p j q. exact (Uniformity.inter D p q). }
  refine '(Uniformity.upward D _ b). intros [x y] e.
  assert (l : finite_join B m x). { exact (u x One.pt). } clear u b. revert l e. elim m using FiniteMeet_rect.
  - intros w _. exact (initial_to _ w).
  - intros i w q. exact (i.2.2.2.2 x w y q).
  - intros i p j q l e. refine '(PropTrunc_rec (HProp.witness (V (f x,f y))) _ l).
    intros [w|w]. exact (p w e.1). exact (q w e.2).
Defined.

Definition uniform_regular {X} (D : Uniformity X) : regular (uniform_topology D).
Proof.
  pose (T := uniform_topology D). apply ((regular_shrink T).2). intros U u x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (u x a)). intros [[E e] [b l]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square e)). intros [H [h [p r]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (ball_neighborhood D h x)). intros [G [g [v s]]].
  apply ptr. refine '(@Sig.pair _ _ G (g,(v,_))). intros y w.
  refine '(PropTrunc_rec (HProp.witness (U y)) _
    ((closure_meets T G y).1 w _ (ball_neighborhood D h y))). intros [z [m n]].
  exact (l y (p _ z _ (s z n) (r y z m))).
Defined.
