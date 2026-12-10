(** * Finite cylinders and neighborhood bases in a product (Willard §8.3) *)
From HoTTM.Mathematics.Topology Require Export Products.
Local Set Universe Minimization ToSet.
Local Open Scope subset_scope.

Section Cylinders.
  Context {J : Type} {Y : J → Type} (T : ∏ j, Topology (Y j)) {K : J → Type}
    (B : ∏ j, K j → Subset (Y j)).
  Let P := ∏ j, Y j.
  Definition cylinder (k : ∑ j, K j) : Subset P := λ z ↦ B k.1 k.2 (z k.1).

  Definition product_subbasis (b : ∏ j, is_basis (T j) (B j)) : subbasis (product_topology T) cylinder.
  Proof.
    pose (G := generated_topology cylinder).
    assert (h : coarser (product_topology T) G).
    { apply (initial_weakest G T _). intro j. apply ((continuous_on_basis G (b j) _).2).
      intro i. exact (generator_open cylinder (j,i)). }
    pose (k := generated_least (product_topology T) cylinder
      (λ i : ∑ j, K j ↦ projection_continuous T i.1 _ (basis_member_open (b i.1) i.2))).
    exact (λ U ↦ (h U,k U)).
  Defined.

  Context (x : P) (b : ∏ j, is_neighborhood_base (T j) (x j) (B j)).
  Let C := finite_meet cylinder.
  Let O := initial_subbasis T (λ j (y : P) ↦ y j).

  Local Definition cylinder_neighborhood (m : FiniteMeet (∑ j, K j)) :
    neighborhood (product_topology T) x (C m).
  Proof.
    elim m using FiniteMeet_rect.
    - exact (open_neighborhood _ (open_full _) One.pt).
    - intros [j k]. exact ((continuity_at_points _ _ _).1 (projection_continuous T j) x _
        (local_base_member (b j) k)).
    - intros a u c v. exact (neighborhood_meet _ u v).
  Defined.

  Local Definition refine_cylinder (m : FiniteMeet _) : finite_meet O m x → basic_neighborhood C x (finite_meet O m).
  Proof.
    elim m using FiniteMeet_rect.
    - intro u. exact (basic_intro C meet_unit u (subset_refl _)).
    - intros [j [U u]] a. refine '(PropTrunc_rec PropTrunc_isprop _
        (((b j).2 U).1 (open_neighborhood (T j) u a))). intros [k [v s]].
      exact (basic_intro C (U := preimage (λ y : P ↦ y j) U) (meet_generator (j,k)) v (λ y ↦ s (y j))).
    - intros l h r k a. refine '(PropTrunc_rec PropTrunc_isprop _ (h a.1)). intros [i [u s]].
      refine '(PropTrunc_rec PropTrunc_isprop _ (k a.2)). intros [j [v t]].
      exact (basic_intro C (U := finite_meet O l ∩ finite_meet O r) (meet_pair i j) (u,v)
        (λ y w ↦ (s y w.1,t y w.2))).
  Defined.

  Definition product_neighborhood_base : is_neighborhood_base (product_topology T) x C.
  Proof.
    refine '((λ i ↦ neighborhood_point (cylinder_neighborhood i)), _). intro U. refine '(_, _).
    - intro n. refine '(PropTrunc_rec PropTrunc_isprop _ ((basis_neighborhood (subbasis_generated O) x U).1 n)).
      intros [m [a s]]. refine '(PropTrunc_rec PropTrunc_isprop _ (refine_cylinder m a)). intros [i [v t]].
      exact (basic_intro C i v (λ y w ↦ s y (t y w))).
    - intro n. refine '(PropTrunc_rec PropTrunc_isprop _ n). intros [i [_ s]].
      exact (neighborhood_upward s (cylinder_neighborhood i)).
  Defined.
End Cylinders.

(** Elimination at a successor index without index equality or transport. *)
Local Definition fin_cases {n} (P : Fin (Nat.succ n) → Type)
  (a : P Nat.first) (b : ∏ i, P (Nat.next i)) (i : Fin (Nat.succ n)) : P i :=
  match i as k in Nat.Fin m return
    match m as l return Fin l → Type with
    | Nat.zero => λ _ ↦ One
    | Nat.succ l => λ v ↦ ∏ Q : Fin (Nat.succ l) → Type,
        Q Nat.first → (∏ j, Q (Nat.next j)) → Q v
    end k
  with
  | Nat.first => λ Q v _ ↦ v
  | Nat.next j => λ Q _ g ↦ g j
  end P a b.

Local Definition fin_absurd (i : Fin Nat.zero) : 0 := match i with end.

Definition finite_intersection_open {X} (T : Topology X) (n : Nat) :
  ∏ U : Fin n → Subset X, (∏ i, is_open T (U i)) → is_open T (indexed_intersection U).
Proof.
  elim n using Nat.Nat_rect.
  - intros U o. apply (open_local T). intros x a.
    exact (local_intro (U := indexed_intersection U) (open_full T) One.pt
      (λ _ _ i ↦ initial_to _ (fin_absurd i))).
  - intros k ih U o. apply (open_local T). intros x a.
    pose (tail := λ i : Fin k ↦ U (Nat.next i)).
    exact (local_intro (U := indexed_intersection U) (open_meet T (o Nat.first) (ih tail (λ i ↦ o (Nat.next i))))
      (a Nat.first,λ i ↦ a (Nat.next i)) (λ y w ↦ fin_cases (λ i ↦ U i y) w.1 w.2)).
Defined.

(** A cylinder over one finite coordinate is a box. Filling the remaining
    coordinates by the whole space computes by finite-index elimination. *)
Local Definition finite_cylinder_box (n : Nat) : ∏ (Y : Fin n → Type)
  (T : ∏ i, Topology (Y i)) (j : Fin n) (U : Subset (Y j)), is_open (T j) U →
  ∑ V : ∏ i, Subset (Y i), (∏ i, is_open (T i) (V i)) ×
    (∏ z : ∏ i, Y i, box V z ↔ U (z j)).
Proof.
  elim n using Nat.Nat_rect.
  - intros Y T j. exact (initial_to _ (fin_absurd j)).
  - intros k ih Y T. refine '(@fin_cases k (λ j ↦ ∏ U : Subset (Y j), is_open (T j) U →
      ∑ V : ∏ i, Subset (Y i), (∏ i, is_open (T i) (V i)) ×
        (∏ z : ∏ i, Y i, box V z ↔ U (z j))) _ _).
    + intros U u. pose (V := fin_cases (λ i ↦ Subset (Y i)) U (λ _ ↦ full)).
      refine '(@Sig.pair _ _ V _). refine '((fin_cases (λ i ↦ is_open (T i) (V i)) u (λ i ↦ open_full _)), _).
      intro z. exact (λ a : box V z ↦ a Nat.first, λ a ↦ fin_cases (λ i ↦ V i (z i)) a (λ _ ↦ One.pt)).
    + intros j U u. pose (w := ih (λ i ↦ Y (Nat.next i)) (λ i ↦ T (Nat.next i)) j U u).
      pose (V := fin_cases (λ i ↦ Subset (Y i)) full w.1).
      refine '(@Sig.pair _ _ V _). refine '((fin_cases (λ i ↦ is_open (T i) (V i)) (open_full _) w.2.1), _).
      intro z. pose (e := w.2.2 (λ i ↦ z (Nat.next i))).
      exact (λ a : box V z ↦ e.1 (λ i ↦ a (Nat.next i)),
        λ a ↦ fin_cases (λ i ↦ V i (z i)) One.pt (e.2 a)).
Defined.

Definition finite_product_box (n : Nat) {Y : Fin n → Type} (T : ∏ i, Topology (Y i)) :
  product_topology T = box_topology T.
Proof.
  apply topology_ext.
  - apply (initial_weakest _ T _). intros j U u.
    pose (w := finite_cylinder_box n Y T j U u).
    exact (transport (λ V ↦ hprop (is_open (box_topology T) V))
      (subset_ext (box w.1) (preimage (λ z : ∏ i, Y i ↦ z j) U) (λ z ↦ (w.2.2 z).1) (λ z ↦ (w.2.2 z).2))
      (box_open T w.1 w.2.1)).
  - intros U u. apply (open_local (product_topology T)). intros x a.
    refine '(PropTrunc_rec PropTrunc_isprop _ (u x a)). intros [[V v] [b s]].
    exact (local_intro (U := U) (finite_intersection_open (product_topology T) n
      (λ i ↦ preimage (λ z : ∏ j, Y j ↦ z i) (V i)) (λ i ↦ projection_continuous T i _ (v i))) b s).
Defined.

