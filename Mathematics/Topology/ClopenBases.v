(** * Clopen neighborhoods in compact Hausdorff spaces *)
From HoTTM.Mathematics.Topology Require Export Continua.
Local Open Scope subset_scope.

(** Intersect all the clopen neighborhoods of x. Any separation of
    this intersection can be detected on a single clopen neighborhood. *)
Section ClopenNeighborhoods.
  Context {X : Type} {T : Topology X} (x : X).
  Let J := ∑ V, clopen T V × V x.
  Let K := λ j : J ↦ j.1.
  Let base := ((full,((open_full T,closed_full T),One.pt)) : J).
  Let cl := λ j : J ↦ j.2.1.2.
  Let A := indexed_intersection K.

  Local Definition down (i j : J) : exists_merely (λ l ↦ K l ⊆ K i ∩ K j).
  Proof.
    apply ptr. refine '(@Sig.pair _ _ (K i ∩ K j,_) (subset_refl _)).
    exact ((open_meet T i.2.1.1 j.2.1.1,closed_meet T (cl i) (cl j)),(i.2.2,j.2.2)).
  Defined.

  Local Definition refine_side (i : J) {U V} (u : is_open T U) (v : is_open T V)
    (s : K i ⊆ U ∪ V) (d : disjoint U V) (b : U x) : A ⊆ U.
  Proof.
    assert (e : K i ∩ U = K i ∩ complement V).
    { apply subset_ext.
      - exact (λ y w ↦ (w.1,λ z ↦ d y (w.2,z))).
      - intros y w. refine '(w.1,_).
        refine '(PropTrunc_rec (HProp.witness (U y)) _ (s y w.1)). intros [a|a].
        + exact a.
        + exact (initial_to _ (w.2 a)). }
    assert (r : clopen T (K i ∩ U)).
    { refine '(open_meet T i.2.1.1 u,_).
      exact (transport (λ W ↦ HProp.carrier (closed T W)) e⁻¹%_eq (closed_difference T (cl i) v)). }
    intros y w. exact (w (K i ∩ U,(r,(i.2.2,b)))).2.
  Defined.

  Definition clopen_intersection_connected (k : compact_space T) (h : hausdorff T) : connected T A.
  Proof.
    refine '(directed_connected h K base down cl k _).
    intros i G H g r s d y z a b p q.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (s x i.2.2)). intros [e|e].
    - exact (d z (refine_side i g r s d e z b,q)).
    - refine '(d y (p,refine_side i r g _ _ e y a)).
      + intros t w. refine '(PropTrunc_rec prop_trunc_is_prop _ (s t w)). intros [v|v].
        * exact (ptr (Sum.inr v)).
        * exact (ptr (Sum.inl v)).
      + intros t w. exact (d t (w.2,w.1)).
  Defined.

  Definition compact_clopen_neighborhood (k : compact_space T) (h : hausdorff T) (t : totally_disconnected T)
    {U : Subset X} (u : is_open T U) (b : U x) :
    exists_merely (λ V ↦ clopen T V × (V x × (V ⊆ U))).
  Proof.
    assert (s : A ⊆ U).
    { intros y a. exact (transport (λ z ↦ HProp.carrier (U z))
        (t _ (clopen_intersection_connected k h) x y (λ i ↦ i.2.2) a) b). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (directed_inside K base down cl k u s)).
    intros [i e]. apply ptr. exact (@Sig.pair _ _ (K i) (i.2.1,(i.2.2,e))).
  Defined.
End ClopenNeighborhoods.

Definition compact_zero_dimensional {X} {T : Topology X} (k : compact_space T)
  (h : hausdorff T) (t : totally_disconnected T) : zero_dimensional T :=
  λ U u x b ↦ compact_clopen_neighborhood x k h t u b.

Definition clopen_separation {X} (T : Topology X) :=
  ∏ x y, (x = y → 0) → exists_merely (λ V ↦ clopen T V × (V x × (V y → 0))).

Definition compact_clopen_separation {X} (s : is_set X) {T : Topology X}
  (k : compact_space T) (h : hausdorff T) :
  totally_disconnected T ↔ clopen_separation T.
Proof.
  refine '(_, _).
  - intros t x y n. refine '(PropTrunc_rec prop_trunc_is_prop _ (hausdorff_t1 h x y n)).
    intros [U [u [b e]]]. refine '(PropTrunc_rec prop_trunc_is_prop _
      (compact_clopen_neighborhood x k h t u b)).
    intros [V [v [a r]]]. apply ptr. exact (@Sig.pair _ _ V (v,(a,λ p ↦ e (r y p)))).
  - intros d A c x y a b. apply (dne (singleton s y x)). intro n.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (d x y n)).
    intros [V [v [r e]]]. exact (e (clopen_constant c v a r y b)).
Defined.
