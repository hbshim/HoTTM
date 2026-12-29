(** * Category and countable intersections *)
From HoTTM.Mathematics.Topology Require Export CompactSubsets.
Local Open Scope subset_scope.

Definition baire {X} (T : Topology X) :=
  ∏ G : ℕ → Subset X, (∏ n, is_open T (G n)) → (∏ n, dense T (G n)) → dense T (indexed_intersection G).
Definition nowhere_dense {X} (T : Topology X) (A : Subset X) :=
  interior T (closure T A) ⊆ empty.
Definition meager {X} (T : Topology X) (A : Subset X) :=
  exists_merely (λ B : ℕ → Subset X ↦ (∏ n, nowhere_dense T (B n)) × covers A B).
Definition g_delta {X} (T : Topology X) (A : Subset X) :=
  exists_merely (λ B : ℕ → Subset X ↦ (∏ n, is_open T (B n)) × (indexed_intersection B = A)).

Definition nested_fip {X} (F : ℕ → Subset X) (a : ∏ n, inhabited (F n))
  (s : ∏ n, F (Nat.succ n) ⊆ F n) : finite_intersection_property F.
Proof.
  assert (b : ∏ i j, later sequence_direction i j → (F j ⊆ F i)).
  { intros i j t. refine '(PropTrunc_rec (HProp.witness (F j ⊆ F i)) _ t). intros [k e].
    refine '(transport (λ n ↦ HProp.carrier (F n ⊆ F i)) e _). clear e.
    elim k using Nat.Nat_rect.
    - rewrite (NaturalArithmetic.add_zero i). exact (subset_refl _).
    - intros m h. rewrite (NaturalArithmetic.add_succ i m).
      exact (λ y w ↦ h y (s _ y w)). }
  intro m. assert (c : exists_merely (λ n ↦ F n ⊆ finite_meet F m)).
  { elim m using FiniteMeet_rect.
    - apply ptr. refine '(@Sig.pair _ _ Nat.zero _). exact (λ _ _ ↦ One.pt).
    - intro i. apply ptr. refine '(@Sig.pair _ _ i _). exact (subset_refl _).
    - intros i p j q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [u l].
      refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [v r].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Direction.directed sequence_direction u v)). intros [n [e t]].
      apply ptr. refine '(@Sig.pair _ _ n _). exact (λ y w ↦ (l y (b u n e y w),r y (b v n t y w))). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ c). intros [n t].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (a n)). intros [x w]. apply ptr. exact (@Sig.pair _ _ x (t x w)).
Defined.

Section DenseIntersections.
  Context {X : Type} (T : Topology X) (A : Subset X).
  Let Z := ∑ x, A x.
  Let S := subspace T A.
  Definition closed_stage := ∑ F, closed T F × (∑ z : Z, neighborhood T z.1 F).
  Context (r : regular T).

  Local Definition stage_inside (U : Subset X) (z : Z) (n : neighborhood T z.1 U) :
    exists_merely (λ a : closed_stage ↦ a.1 ⊆ U).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [G [g [b t]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((regular_closed_base T).1 r G g _ b)). intros [F [c [v s]]].
    apply ptr. refine '(@Sig.pair _ _ (F,(c,(z,v))) _). exact (λ y w ↦ t y (s y w)).
  Defined.

  (** A specified closed refinement lets us iterate by ordinary
      recursion. Regularity alone supplies only a truncated refinement. *)
  Definition g_delta_baire (k : compact_space T) (d : g_delta T A)
    (refine_stage : ∏ V : Subset X,
      exists_merely (λ q : closed_stage ↦ q.1 ⊆ V) → ∑ q : closed_stage, q.1 ⊆ V) : baire S.
  Proof.
    intros U o h x. apply ((closure_meets S _ x).2). intros V v.
    refine '(PropTrunc_rec prop_trunc_is_prop _ d). intros [G [g e]].
    pose (W := relative_extension A).
    refine '(PropTrunc_rec prop_trunc_is_prop _
      (stage_inside (W V) x ((relative_neighborhood T A x V).1 v))). intros [a l].
    pose (R := λ n (p q : closed_stage) ↦ HProp.carrier (q.1 ⊆ p.1 ∩ (G n ∩ W (U n)))).
    assert (step : ∏ n p, exists_merely (R n p)).
    { intros n [F [c [z b]]]. refine '(PropTrunc_rec prop_trunc_is_prop _ b). intros [H [t [j f]]].
      pose (m := induced_continuous T (@Sig.pr1 X (λ y ↦ HProp.carrier (A y))) H t).
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((closure_meets S _ z).1 (h n z) _
        (open_neighborhood S m j))). intros [y [u w]].
      refine '(stage_inside _ y _). refine '(neighborhood_meet T _ (neighborhood_meet T _ _)).
      - exact (local_intro t u f).
      - exact (open_neighborhood T (g n) (mem_eq e⁻¹%_eq y.1 y.2 n)).
      - exact ((relative_neighborhood T A y _).1 (open_neighborhood S (o n) w)). }
    pose (next := λ n (p : closed_stage) ↦ refine_stage (p.1 ∩ (G n ∩ W (U n))) (step n p)).
    pose (p := Nat.Nat_rect (λ _ ↦ closed_stage) a (λ n r ↦ (next n r).1)).
    assert (s : ∏ n, R n (p n) (p (Nat.succ n))).
    { exact (λ n ↦ (next n (p n)).2). }
    pose (F := λ n ↦ (p n).1).
    assert (i : ∏ n, inhabited (F n)).
    { intro n. apply ptr. exact (@Sig.pair _ _ (p n).2.2.1.1 (neighborhood_point (p n).2.2.2)). }
    pose (q := nested_fip F i (λ n y w ↦ (s n y w).1)).
    refine '(PropTrunc_rec prop_trunc_is_prop _
      (filter_fip (compact_filter k) F (λ n ↦ (p n).2.1) q)). intros [y w].
    pose (t := mem_eq e y (λ n ↦ (s n y (w (Nat.succ n))).2.1)).
    apply ptr. refine '(@Sig.pair _ _ (y,t) _). refine '(_, _).
    - exact (l y (w Nat.zero) t).
    - intro n. exact ((s n y (w (Nat.succ n))).2.2 t).
  Defined.
End DenseIntersections.

(** A set of second category in itself need only meet every countable
    intersection of dense opens. Density is the stronger Baire property. *)
Definition second_category {X} (T : Topology X) := meager T full → 0.

Definition nowhere_dense_complement {X} {T : Topology X} {U : Subset X}
  (u : is_open T U) (d : dense T U) : nowhere_dense T (complement U).
Proof.
  intros x n. apply ((closure_neighborhood T U x).1 (d x) _ n).
  intros y w. exact (closure_of_closed (closed_complement T u) y w.1 w.2).
Defined.

Definition dense_exterior {X} {T : Topology X} (I : InteriorOn T)
  {A : Subset X} (a : nowhere_dense T A) :
  dense T (small_interior I (complement A)).
Proof.
  intro x. apply ((closure_neighborhood T _ x).2). intros U n h.
  apply (a x). refine '(neighborhood_upward _ n).
  intros y b. apply ((closure_negative T A y).2). intro v.
  exact (h y (b,(interior_spec I _ y).2 v)).
Defined.

Definition second_category_iff {X} (T : Topology X) :
  second_category T ↔
  (∏ G : ℕ → Subset X, (∏ n, is_open T (G n)) → (∏ n, dense T (G n)) →
    inhabited (indexed_intersection G)).
Proof.
  refine '(_, _).
  - intros h G o d. apply (dne (inhabited (indexed_intersection G))). intro e.
    apply h. apply ptr. refine '(@Sig.pair _ _ (λ i ↦ complement (G i)) _).
    refine '((λ i ↦ nowhere_dense_complement (o i) (d i)), _).
    intros x _. apply (dne (indexed_union (λ i ↦ complement (G i)) x)). intro k.
    apply e. apply ptr. refine '(@Sig.pair _ _ x _).
    intro i. apply (dne (G i x)). intro a.
    exact (k (union_intro (λ j ↦ complement (G j)) i x a)).
  - intros h m. refine '(PropTrunc_rec (HProp.witness empty_prop) _ m).
    intros [B [a b]]. pose (I := classical_interiors T).
    pose (G := λ i ↦ small_interior I (complement (B i))).
    refine '(PropTrunc_rec (HProp.witness empty_prop) _
      (h G (λ i ↦ interior_open I _) (λ i ↦ dense_exterior I (a i)))).
    intros [x w]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (b x One.pt)).
    intros [i t]. exact (small_interior_below I _ x (w i) t).
Defined.

(** Restrict the closed sets to the first compact member. Compactness
    of the ambient space plays no role. *)
Definition nested_compact {X} {T : Topology X} (F : ℕ → Subset X)
  (k : compact T (F Nat.zero)) (c : ∏ n, closed T (F n)) (a : ∏ n, inhabited (F n))
  (s : ∏ n, F (Nat.succ n) ⊆ F n) : inhabited (indexed_intersection F).
Proof.
  pose (i := @Sig.pr1 X (λ x ↦ HProp.carrier (F Nat.zero x))).
  pose (B := λ n ↦ preimage i (F n)).
  assert (b : ∏ n, inhabited (B n)).
  { intro n. assert (u : F n ⊆ F Nat.zero).
    { elim n using Nat.Nat_rect.
      - exact (subset_refl _).
      - intros j e x t. exact (e x (s j x t)). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (a n)). intros [x w].
    apply ptr. exact (@Sig.pair _ _ (x,u x w) w). }
  pose (l := compact_filter ((compact_subspace T _).1 k)).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (filter_fip l B
    (λ n ↦ closed_preimages (induced_continuous T i) _ (c n))
    (nested_fip B b (λ n z ↦ s n z.1)))).
  intros [z w]. apply ptr. exact (@Sig.pair _ _ z.1 w).
Defined.

(** Local compactness supplies the initial compact member. Thereafter
    only closed neighborhoods have to be selected simultaneously. *)
(** @math [7.5.50] Locally compact Hausdorff case, with the closed-stage selector. *)
Definition locally_compact_baire {X} {T : Topology X} (l : locally_compact T) (h : hausdorff T)
  (choose : ∏ V : Subset X, exists_merely (λ q : closed_stage T full ↦ q.1 ⊆ V) →
    ∑ q : closed_stage T full, q.1 ⊆ V) : baire T.
Proof.
  intros G o d x. apply ((closure_meets T _ x).2). intros U u.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (l x U u)). intros [K [k [b t]]].
  pose (C := closed_stage T full).
  assert (step : ∏ n (p : C), exists_merely (λ q : C ↦ q.1 ⊆ p.1 ∩ G n)).
  { intros n [A [c [z v]]]. refine '(PropTrunc_rec prop_trunc_is_prop _ v).
    intros [V [w [j s]]]. refine '(PropTrunc_rec prop_trunc_is_prop _
      ((closure_meets T _ z.1).1 (d n z.1) V (open_neighborhood T w j))). intros [y [r a]].
    pose (e := neighborhood_meet T (local_intro (U := A) w r s) (open_neighborhood T (o n) a)).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (l y _ e)). intros [B [m [nhood f]]].
    apply ptr. refine '(@Sig.pair _ _ (B,(compact_closed h m,((y,One.pt),nhood))) f). }
  pose (next := λ n (p : C) ↦ choose (p.1 ∩ G n) (step n p)).
  pose (a := ((K,(compact_closed h k,((x,One.pt),b))) : C)).
  pose (p := Nat.Nat_rect (λ _ ↦ C) a (λ n r ↦ (next n r).1)).
  pose (F := λ n ↦ (p n).1).
  assert (s : ∏ n, F (Nat.succ n) ⊆ F n ∩ G n).
  { exact (λ n ↦ (next n (p n)).2). }
  assert (i : ∏ n, inhabited (F n)).
  { intro n. apply ptr. exact (@Sig.pair _ _ (p n).2.2.1.1 (neighborhood_point (p n).2.2.2)). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (nested_compact (T := T) F k
    (λ n ↦ (p n).2.1) i (λ n y w ↦ (s n y w).1))).
  intros [y w]. apply ptr. refine '(@Sig.pair _ _ y _).
  exact (t y (w Nat.zero),λ n ↦ (s n y (w (Nat.succ n))).2).
Defined.
