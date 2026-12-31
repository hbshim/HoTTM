(** * The proximity of a compact Hausdorff space *)
From HoTTM.Mathematics.Topology Require Export UniformProximity.
Local Open Scope subset_scope.

Definition elementary_near {X} (T : Topology X) (A B : Subset X) := meets (closure T A) (closure T B).

Definition elementary_proximity {X} (s : is_set X) (T : Topology X)
  (k : compact_space T) (h : hausdorff T) : Proximity X.
Proof.
  refine 'Proximity.literal {| near := elementary_near T; empty_far := _; overlap := _;
    symmetric := _; additive := _; separate := _ |}.
  - intros A w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [x a].
    exact (a.1 _ (closed_empty T) (subset_refl _)).
  - intros A B w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [x a]. apply ptr.
    exact (@Sig.pair _ _ x (closure_above T A x a.1,closure_above T B x a.2)).
  - intros A B w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [x a]. apply ptr.
    exact (@Sig.pair _ _ x (a.2,a.1)).
  - intros A B C. pose (union_law := closure_join T B C). refine '(_, _).
    + intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [x [a t]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (mem_eq union_law x t)). intros [b|c].
      * apply ptr. apply Sum.inl. apply ptr. exact (@Sig.pair _ _ x (a,b)).
      * apply ptr. apply Sum.inr. apply ptr. exact (@Sig.pair _ _ x (a,c)).
    + intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [p|q].
      * refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [x [a b]]. apply ptr.
        exact (@Sig.pair _ _ x (a,mem_eq union_law⁻¹%_eq x (ptr (Sum.inl b)))).
      * refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [x [a c]]. apply ptr.
        exact (@Sig.pair _ _ x (a,mem_eq union_law⁻¹%_eq x (ptr (Sum.inr c)))).
  - intros A B n.
    pose (compact_part := λ U : Subset X ↦ compact_closure_in k (A := U) (λ _ _ ↦ One.pt)).
    pose (p := disjoint_compact_separation h
      (compact_part A)
      (compact_part B)).
    assert (t : disjoint (closure T A) (closure T B)).
    { intros x w. apply n. apply ptr. exact (@Sig.pair _ _ x w). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (p t)). intros [U [V [[u a] [[v b] d]]]].
    apply ptr. refine '(@Sig.pair _ _ U _). refine '(@Sig.pair _ _ V _). refine '(d,_). refine '(_, _).
    + intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [x r].
      exact (closure_of_closed (closed_complement T u) x r.2 (a x r.1)).
    + intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [x r].
      exact (closure_of_closed (closed_complement T v) x r.2 (b x r.1)).
Defined.

Definition elementary_compatible {X} (s : is_set X) (T : Topology X) (k : compact_space T)
  (h : hausdorff T) (U : Subset X) :
  let S := proximity_topology (elementary_proximity s T k h) s in
  is_open T U ↔ is_open S U.
Proof.
  refine '(_, _).
  - intros u x a w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [y [b c]].
    pose (p := closure_of_closed ((t1_singletons s T).1 (hausdorff_t1 h) x) y b).
    exact (closure_of_closed (closed_complement T u) y c (transport (λ z ↦ HProp.carrier (U z)) p⁻¹%_eq a)).
  - intro u. apply (open_local T). intros x a. apply (dne (neighborhood T x U)). intro n.
    apply (u x a). apply ptr. refine '(@Sig.pair _ _ x _). refine '(closure_above T (singleton s x) x (refl x),_).
    apply ((closure_negative T _ x).2). intro m. exact (n (neighborhood_upward (mem_eq (complement_involution U)) m)).
Defined.

Definition compact_proximity_unique {X} (s : is_set X) (D : Proximity X)
  (k : compact_space (proximity_topology D s)) (A B : Subset X) :
  near D A B ↔ elementary_near (proximity_topology D s) A B.
Proof.
  pose (T := proximity_topology D s).
  pose (closure_law := proximity_closure D s). refine '(_, _).
  - intro a. apply (dne (elementary_near T A B)). intro n.
    pose (F := closure T A).
    pose (J := ∑ G, is_open T G × (near D G B → 0)). pose (U := λ j : J ↦ j.1).
    assert (v : covers F U).
    { intros x b. assert (p : strong_inclusion D (singleton s x) (complement B)).
      { intro r. apply n. apply ptr. refine '(@Sig.pair _ _ x _).
        exact (b,(closure_law B x).2
          (near_up_right D (mem_eq (complement_involution B)) r)). }
      refine '(PropTrunc_rec prop_trunc_is_prop _ (strong_interpolate D p)). intros [V [e t]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((proximity_neighborhood D s x V).2 e)). intros [G [g [w l]]].
      apply ptr. refine '(@Sig.pair _ _ (G,(g,_)) w). intro m.
      exact (t (near_up D l (B := B) (E := complement (complement B)) (λ _ ↦ double_negation_intro) m)). }
    refine '(PropTrunc_rec (HProp.witness empty_prop) _
      (compact_closure_in k (A := A) (λ _ _ ↦ One.pt) J U (λ i ↦ i.2.1) v)). intros [m t].
    assert (r : near D B (finite_join U m)).
    { exact (near_up_right D (B := A) (C := finite_join U m)
        (λ x b ↦ t x (closure_above T A x b)) (Proximity.symmetric D a)). }
    clear t. revert r. elim m using FiniteMeet_rect.
    + intro b. exact (Proximity.empty_far D B (Proximity.symmetric D b)).
    + intros j b. exact (j.2.2 (Proximity.symmetric D b)).
    + intros i p j q b. refine '(PropTrunc_rec (HProp.witness empty_prop) _
        ((Proximity.additive D B _ _).1 b)). intros [w|w]. exact (p w). exact (q w).
  - intro w. refine '(PropTrunc_rec (HProp.witness (near D A B)) _ w). intros [x [a b]].
    apply (dne (near D A B)). intro n.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (Proximity.separate D A B n)).
    intros [U [V [d [p q]]]].
    assert (l : U x).
    { apply (dne (U x)). intro r. apply p.
      exact (near_up_right D (B := singleton s x) (C := complement U)
        (λ y e ↦ transport (λ z ↦ HProp.carrier (complement U z)) e⁻¹%_eq r)
        (Proximity.symmetric D ((closure_law A x).1 a))). }
    apply q. exact (near_up_right D (B := singleton s x) (C := complement V)
      (λ y e t ↦ d x (l,transport (λ z ↦ HProp.carrier (V z)) e t))
      (Proximity.symmetric D ((closure_law B x).1 b))).
Defined.
