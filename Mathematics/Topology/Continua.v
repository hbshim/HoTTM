(** * Continua and intersections of decreasing families *)
From HoTTM.Mathematics.Topology Require Export Components.
Local Open Scope subset_scope.

Definition continuum {X} (T : Topology X) :=
  compact_space T × (hausdorff T × connected_space T).

Definition subcontinuum {X} (T : Topology X) (K : Subset X) :=
  compact T K × connected T K.

Definition irreducible_about {X} (T : Topology X) (K A : Subset X) :=
  subcontinuum T K × ((A ⊆ K) × (∏ B, subcontinuum T B → (A ⊆ B) → (B ⊆ K) → (K ⊆ B))).

Section Intersections.
  Context {X J : Type} {T : Topology X} (h : hausdorff T) (K : J → Subset X)
    (base : J) (down : ∏ i j, exists_merely (λ l ↦ K l ⊆ K i ∩ K j))
    (cl : ∏ j, closed T (K j)).
  Let A := indexed_intersection K.

  (** If U contains the intersection, the sets U together with the
      complements of individual members cover K at the base index.
      A finite subcover gives a single index by directedness. *)
  Definition directed_inside (k : compact T (K base)) {U : Subset X} (u : is_open T U) (a : A ⊆ U) :
    exists_merely (λ i ↦ K i ⊆ U).
  Proof.
    pose (B := λ j ↦ complement (K j) ∪ U).
    assert (o : ∏ j, is_open T (B j)).
    { intro j. exact (open_join T (U := complement (K j)) (V := U) (cl j) u). }
    assert (v : covers (K base) B).
    { intros x _. apply (dne (indexed_union B x)). intro n.
      assert (b : A x).
      { intro j. apply (dne (K j x)). intro e. exact (n (union_intro B j x (ptr (Sum.inl e)))). }
      exact (n (union_intro B base x (ptr (Sum.inr (a x b))))). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (k J B o v)). intros [m s].
    assert (r : exists_merely (λ i ↦ K i ∩ finite_join B m ⊆ U)).
    { clear s. elim m using FiniteMeet_rect.
      - apply ptr. refine '(@Sig.pair _ _ base _). exact (λ _ w ↦ initial_to _ w.2).
      - intro j. apply ptr. refine '(@Sig.pair _ _ j _). intros x w.
        refine '(PropTrunc_rec (HProp.witness (U x)) _ w.2). intros [e|b].
        + exact (initial_to _ (e w.1)).
        + exact b.
      - intros i p j q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [l g].
        refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [r t].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (down l r)). intros [b d].
        apply ptr. refine '(@Sig.pair _ _ b _). intros x w.
        refine '(PropTrunc_rec (HProp.witness (U x)) _ w.2). intros [w1|w2].
        + exact (g x ((d x w.1).1,w1)).
        + exact (t x ((d x w.1).2,w2)). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ r). intros [j t].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (down base j)). intros [l d].
    apply ptr. refine '(@Sig.pair _ _ l _). intros x w. exact (t x ((d x w).2,s x (d x w).1)).
  Defined.

  Definition directed_inhabited (k : compact T (K base)) (b : ∏ j, inhabited (K j)) : inhabited A.
  Proof.
    apply (dne (inhabited A)). intro n.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _
      (directed_inside k (open_empty T) (λ x w ↦ n (ptr (@Sig.pair _ _ x w))))).
    intros [i e]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (b i)).
    intros [x a]. exact (e x a).
  Defined.

  Local Definition compact_part (k0 : compact T (K base)) {U : Subset X} (u : is_open T U) : compact T (A ∩ complement U).
  Proof.
    refine '(compact_of_closure_fixed (T := T) (B := A ∩ complement U) k0 _ (λ x w ↦ w.1 base)).
    intros x w. refine '(_, _).
    - intro j. exact (w _ (cl j) (λ y t ↦ t.1 j)).
    - intro a. apply ((closure_negative T (A ∩ complement U) x).1 w).
      exact (local_intro (U := complement (A ∩ complement U)) u a (λ y e t ↦ t.2 e)).
  Defined.

  (** It suffices that a disjoint open cover of a member cannot
      distinguish two points of the intersection. *)
  Definition directed_connected (k0 : compact T (K base))
    (one_side : ∏ i G H, is_open T G → is_open T H → (K i ⊆ G ∪ H) → disjoint G H →
      ∏ x y, A x → A y → G x → H y → 0) : connected T A.
  Proof.
    intros U V u v s d x y a b p q.
    assert (e : disjoint (A ∩ complement V) (A ∩ complement U)).
    { intros z w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (s z w.1.1)).
      intros [r|r]. exact (w.2.2 r). exact (w.1.2 r). }
    refine '(PropTrunc_rec (HProp.witness empty_prop) _
      (disjoint_compact_separation h (compact_part k0 v) (compact_part k0 u) e)).
    intros [G [H [[g l] [[r t] m]]]].
    assert (cover_A : A ⊆ G ∪ H).
    { intros z w. refine '(PropTrunc_rec prop_trunc_is_prop _ (s z w)). intros [i|j].
      + exact (ptr (Sum.inl (l z (w,λ j ↦ d z (w,(i,j)))))).
      + exact (ptr (Sum.inr (t z (w,λ i ↦ d z (w,(i,j)))))). }
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (directed_inside k0 (open_join T g r) cover_A)).
    intros [i w]. exact (one_side i G H g r w m x y a b
      (l x (a,λ j ↦ d x (a,(p,j)))) (t y (b,λ j ↦ d y (b,(j,q))))).
  Defined.

  Definition directed_subcontinuum (k0 : compact T (K base)) (c : ∏ j, connected T (K j)) : subcontinuum T A.
  Proof.
    refine '(_, _).
    - refine '(compact_of_closure_fixed (T := T) (B := A) k0 _ (λ x w ↦ w base)).
      intros x w j. exact (w _ (cl j) (λ y t ↦ t j)).
    - apply (directed_connected k0). intros i G H g r w m x y a b.
      exact (c i G H g r w (λ z e ↦ m z e.2) x y (a i) (b i)).
  Defined.
End Intersections.

Definition cut_point {X} (s : is_set X) (T : Topology X) (p : X) :=
  connected T (complement (singleton s p)) → 0.
Definition cutting {X} (s : is_set X) (T : Topology X) (p : X) (U V : Subset X) :=
  (is_open T U × inhabited U) × ((is_open T V × inhabited V) ×
    (disjoint U V × (U ∪ V = complement (singleton s p)))).
Definition separates_at {X} (s : is_set X) (T : Topology X) (p x y : X) :=
  exists_merely (λ U ↦ ∑ V, cutting s T p U V × (U x × V y)).

(** The ambient convention for subcontinua assumes a Hausdorff space. *)
Definition subcontinuum_space {X} {T : Topology X} (h : hausdorff T)
  (A : Subset X) (c : subcontinuum T A) : continuum (subspace T A) :=
  ((compact_subspace T A).1 c.1,(hausdorff_subspace h A,(connected_subspace T A).1 c.2)).

Definition intersection_of_continua {X J} {T : Topology X} (h : hausdorff T)
  (K : J → Subset X) (base : J) (down : ∏ i j, exists_merely (λ l ↦ K l ⊆ K i ∩ K j))
  (c : ∏ j, subcontinuum T (K j)) (b : ∏ j, inhabited (K j)) :
  inhabited (indexed_intersection K) × subcontinuum T (indexed_intersection K).
Proof.
  pose (cl := λ j ↦ compact_closed h (c j).1).
  exact (directed_inhabited K base down cl (c base).1 b,
    directed_subcontinuum h K base down cl (c base).1 (λ j ↦ (c j).2)).
Defined.

(** A closed piece with only one possible boundary point cannot split
    off an open part away from that point in a connected space. *)
Definition connected_with_boundary_point {X} (s : is_set X) {T : Topology X}
  (c : connected_space T) {U : Subset X} (u : is_open T U)
  (p : X) (a : closed T (U ∪ singleton s p)) : connected T (U ∪ singleton s p).
Proof.
  pose (A := U ∪ singleton s p).
  assert (b : A p). { exact (ptr (Sum.inr (refl p))). }
  assert (side : ∏ G H, is_open T G → is_open T H → (A ⊆ G ∪ H) →
      disjoint A (G ∩ H) → G p → disjoint A H).
  { intros G H g h cov d e y w.
    assert (r : A ∩ H ⊆ U).
    { intros z t. refine '(PropTrunc_rec (HProp.witness (U z)) _ t.1). intros [m|q].
      - exact m.
      - exact (initial_to _ (d p (b,(e,transport (λ i ↦ HProp.carrier (H i)) q t.2)))). }
    refine '(c (G ∪ complement A) (U ∩ H) (open_join T g a) (open_meet T u h)
      _ _ p y One.pt One.pt (ptr (Sum.inl e)) (r y w,w.2)).
    - intros z _. elim (lem (A z)) using Sum.Sum_rect.
      + intro t. refine '(PropTrunc_rec prop_trunc_is_prop _ (cov z t)). intros [m|q].
        * exact (ptr (Sum.inl (ptr (Sum.inl m)))).
        * exact (ptr (Sum.inr (r z (t,q),q))).
      + intro n. exact (ptr (Sum.inl (ptr (Sum.inr n)))).
    - intros z t. assert (f : A z). { exact (ptr (Sum.inl t.2.2.1)). }
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ t.2.1). intros [m|n].
      + exact (d z (f,(m,t.2.2.2))).
      + exact (n f). }
  intros G H g h cov d x y i j m n.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (cov p b)). intros [e|e].
  - exact (side G H g h cov d e y (j,n)).
  - refine '(side H G h g _ (λ z t ↦ d z (t.1,(t.2.2,t.2.1))) e x (i,m)).
    intros z t. refine '(PropTrunc_rec prop_trunc_is_prop _ (cov z t)). intros [l|r].
    + exact (ptr (Sum.inr l)).
    + exact (ptr (Sum.inl r)).
Defined.

Definition cutting_left {X} {s : is_set X} {T : Topology X} (c : continuum T)
  {p : X} {U V} (k : cutting s T p U V) : subcontinuum T (U ∪ singleton s p).
Proof.
  assert (a : U ∪ singleton s p = complement V).
  { apply subset_ext.
    - intros y b v. refine '(PropTrunc_rec (HProp.witness empty_prop) _ b). intros [u|e].
      + exact (k.2.2.1 y (u,v)).
      + exact (mem_eq k.2.2.2 y (ptr (Sum.inr v)) e).
    - intros y n. elim (lem (singleton s p y)) using Sum.Sum_rect.
      + intro e. exact (ptr (Sum.inr e)).
      + intro e. refine '(PropTrunc_rec prop_trunc_is_prop _ (mem_eq k.2.2.2⁻¹%_eq y e)).
        intros [u|v]. exact (ptr (Sum.inl u)). exact (initial_to _ (n v)). }
  pose (b := transport (λ W ↦ HProp.carrier (closed T W)) a⁻¹%_eq (closed_complement T k.2.1.1)).
  exact (closed_compact c.1 b,connected_with_boundary_point s c.2.2 k.1.1 p b).
Defined.

Definition cutting_sym {X} {s : is_set X} {T : Topology X} {p : X} {U V}
  (k : cutting s T p U V) : cutting s T p V U.
Proof.
  refine '(k.2.1,(k.1,(_, _))).
  { intros z w. exact (k.2.2.1 z (w.2,w.1)). }
  refine '(_ · k.2.2.2)%_eq. apply subset_ext.
  - intros z w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|a].
    + exact (ptr (Sum.inr a)).
    + exact (ptr (Sum.inl a)).
  - intros z w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|a].
    + exact (ptr (Sum.inr a)).
    + exact (ptr (Sum.inl a)).
Defined.

Definition cutting_right {X} {s : is_set X} {T : Topology X} (c : continuum T)
  {p : X} {U V} (k : cutting s T p U V) : subcontinuum T (V ∪ singleton s p) :=
  cutting_left c (cutting_sym k).
