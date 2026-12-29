(** * Compactifications and the point at infinity *)
From HoTTM.Mathematics.Topology Require Export CompactSubsets.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition dense_range {X Y} (S : Topology Y) (f : X → Y) := dense S (direct_image f full).
Definition compactification {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  compact_space S × (hausdorff S × (embedding T S f × dense_range S f)).
Definition dominates {X Y Z} (S : Topology Y) (R : Topology Z) (f : X → Y) (g : X → Z) :=
  exists_merely (λ q : Y → Z ↦ continuous S R q × (q ∘ f ∼ g)).

(** @math [7.3.70] Continuous extensions from dense image into a Hausdorff set agree. *)
Definition extension_unique {X Y Z} {S : Topology Y} {R : Topology Z} {f : X → Y}
  (s : is_set Z) (d : dense_range S f) (h : hausdorff R)
  {p q : Y → Z} (a : continuous S R p) (b : continuous S R q) (e : p ∘ f ∼ q ∘ f) : p = q.
Proof.
  apply (dense_agreement s h a b d). intros y w. refine '(PropTrunc_rec (s (p y) (q y)) _ w).
  intros [[x t] r]. exact (transport (λ z ↦ p z = q z) r (e x)).
Defined.

Definition equivalent_compactifications {X Y Z} {S : Topology Y} {R : Topology Z}
  {f : X → Y} {g : X → Z} (sy : is_set Y) (sz : is_set Z)
  (dy : dense_range S f) (dz : dense_range R g) (hy : hausdorff S) (hz : hausdorff R)
  {p : Y → Z} {q : Z → Y} (a : continuous S R p) (b : continuous R S q)
  (e : p ∘ f ∼ g) (r : q ∘ g ∼ f) : (q ∘ p = id Y) × (p ∘ q = id Z).
Proof.
  refine '(_, _).
  - apply (extension_unique sy dy hy (continuous_compose a b) (continuous_id S)).
    intro x. exact (ap q (e x) · r x)%_eq.
  - apply (extension_unique sz dz hz (continuous_compose b a) (continuous_id R)).
    intro x. exact (ap p (r x) · e x)%_eq.
Defined.

Section Infinity.
  Context {X : Type} (T : Topology X).
  Let i := @Sum.inl X One.
  Let infinity := @Sum.inr X One One.pt.
  Definition enlarged (A : Subset X) (P : HProp) : Subset (X + One) :=
    @Sum.Sum_rect X One (λ _ ↦ HProp) A (λ _ ↦ P).

  Definition at_infinity (U : Subset (X + One)) :=
    exists_merely (λ K ↦ compact T K × (closed T K × (complement K ⊆ preimage i U))).

  Definition one_point : Topology (X + One).
  Proof.
    refine 'Topology.literal {| is_open := λ U ↦ and (is_open T (preimage i U))
      (forall_hprop (λ _ : U infinity ↦ at_infinity U)); open_full := _; open_meet := _; open_local := _ |}.
    - refine '(open_full T,_). intros _. apply ptr. refine '(@Sig.pair _ _ empty _).
      exact (compact_empty T,(closed_empty T,λ _ _ ↦ One.pt)).
    - intros U V u v. refine '(open_meet T u.1 v.1,_). intro w.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (u.2 w.1)). intros [A [a [c s]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (v.2 w.2)). intros [B [b [d t]]].
      apply ptr. refine '(@Sig.pair _ _ (A ∪ B) _). refine '(compact_join a b,(closed_join T c d,_)).
      intros x n. exact (s x (λ y ↦ n (ptr (Sum.inl y))),t x (λ y ↦ n (ptr (Sum.inr y)))).
    - intros U h. refine '(_, _).
      + apply (open_local T). intros x y. refine '(PropTrunc_rec prop_trunc_is_prop _ (h (i x) y)).
        intros [V [v [a s]]]. exact (local_intro (U := preimage i U) v.1 a (λ z ↦ s (i z))).
      + intro b. refine '(PropTrunc_rec prop_trunc_is_prop _ (h infinity b)). intros [V [v [a s]]].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (v.2 a)). intros [K [k [c t]]].
        apply ptr. refine '(@Sig.pair _ _ K _). exact (k,(c,λ z r ↦ s _ (t z r))).
  Defined.

  Definition one_point_embedding : embedding T one_point i.
  Proof.
    refine '(_, _).
    - intros x y e. exact (ap (@Sum.Sum_rect X One (λ _ ↦ X) (id X) (λ _ ↦ x)) e).
    - refine '(_, _).
      + intros U u. exact (induced_continuous one_point i (enlarged U empty_prop) (u,initial_to _)).
      + exact (λ U u ↦ u.1).
  Defined.

  Definition one_point_compact : compact_space one_point.
  Proof.
    intros J B o c. refine '(PropTrunc_rec prop_trunc_is_prop _ (c infinity One.pt)). intros [j a].
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((o j).2 a)). intros [K [k [d t]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (k J (λ r ↦ preimage i (B r))
      (λ r ↦ (o r).1) (λ x _ ↦ c (i x) One.pt))). intros [m s].
    apply ptr. refine '(@Sig.pair _ _ (meet_pair (meet_generator j) m) _). intros [x|[]] _.
    - elim (lem (K x)) using Sum.Sum_rect.
      + intro b. exact (ptr (Sum.inr (finite_join_map i B m x (s x b)))).
      + intro n. exact (ptr (Sum.inl (t x n))).
    - exact (ptr (Sum.inl a)).
  Defined.

  Definition one_point_dense (n : compact_space T → 0) : dense_range one_point i.
  Proof.
    intros [x|[]].
    - exact (closure_above one_point _ _ (image_intro i full x One.pt)).
    - intros V v s. apply (dne (V infinity)). intro e.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (v.2 e)). intros [K [k [c t]]].
      apply n. intros J B o w. refine '(PropTrunc_rec prop_trunc_is_prop _ (k J B o (λ x _ ↦ w x One.pt))).
      intros [m l]. apply ptr. refine '(@Sig.pair _ _ m _). intros x _.
      exact (l x (dne (K x) (λ r ↦ t x r (s _ (image_intro i full x One.pt))))).
  Defined.

  Definition separates_infinity (h : hausdorff T) (l : locally_compact T) (x : X) :
    separates one_point (i x) infinity.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((compact_neighborhoods h).1 l x)). intros [K [k v]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [U [u [a t]]].
    pose (d := compact_closed h k). pose (V := enlarged (complement K) unit_prop).
    apply ptr. refine '(@Sig.pair _ _ (enlarged U empty_prop) _). refine '(@Sig.pair _ _ V _).
    assert (o : is_open one_point V).
    { refine '(d,_). intros _. apply ptr. refine '(@Sig.pair _ _ K _). exact (k,(d,subset_refl _)). }
    refine '(((u,initial_to _),a),((o,One.pt),_)). intros [y|p] w.
    - exact (w.2 (t y w.1)).
    - exact w.1.
  Defined.

  Definition one_point_hausdorff (h : hausdorff T) (l : locally_compact T) : hausdorff one_point.
  Proof.
    intros [x|[]] [y|[]] n.
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (h x y (λ e ↦ n (ap i e)))).
      intros [U [V [[u a] [[v b] d]]]]. apply ptr.
      refine '(@Sig.pair _ _ (enlarged U empty_prop) _). refine '(@Sig.pair _ _ (enlarged V empty_prop) _).
      refine '(((u,initial_to _),a),(((v,initial_to _),b),_)). intros [z|p] w.
      + exact (d z w).
      + exact w.1.
    - exact (separates_infinity h l x).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (separates_infinity h l y)).
      intros [U [V [u [v d]]]]. apply ptr. refine '(@Sig.pair _ _ V _). refine '(@Sig.pair _ _ U _).
      refine '(v,(u,_)). intros z w. exact (d z (w.2,w.1)).
    - exact (initial_to _ (n (refl _))).
  Defined.

  (** @math [7.4.40] Add the point at infinity to a noncompact locally compact Hausdorff space. *)
  Definition one_point_compactification (h : hausdorff T) (l : locally_compact T) (n : compact_space T → 0) :
    compactification T one_point i :=
    (one_point_compact,(one_point_hausdorff h l,(one_point_embedding,one_point_dense n))).
End Infinity.
