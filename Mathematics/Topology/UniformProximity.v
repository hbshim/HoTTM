(** * Proximity induced by a uniformity *)
From HoTTM.Mathematics.Topology Require Export Proximity.
Local Open Scope subset_scope.

Definition close_pair {X} (E : Subset (X × X)) (A B : Subset X) :=
  exists_merely (λ x ↦ ∑ y, A x × (B y × E (x,y))).
Definition thickening {X} (E : Subset (X × X)) (A : Subset X) : Subset X :=
  λ y ↦ exists_merely (λ x ↦ A x × E (x,y)).

Section Induced.
  Context {X : Type} (D : Uniformity X).
  Definition uniformly_near (A B : Subset X) :=
    forall_hprop (λ E ↦ forall_hprop (λ _ : entourage D E ↦ close_pair E A B)).

  Definition uniformly_far {A B} (n : uniformly_near A B → 0) :
    exists_merely (λ E ↦ entourage D E × (close_pair E A B → 0)).
  Proof.
    apply (dne (exists_merely (λ E ↦ entourage D E × (close_pair E A B → 0)))).
    intro k. apply n. intros E e. apply (dne (close_pair E A B)). intro r.
    apply k. apply ptr. exact (@Sig.pair _ _ E (e,r)).
  Defined.

  Local Definition add_near (A B C : Subset X) :
    uniformly_near A (B ∪ C) ↔ merely (uniformly_near A B + uniformly_near A C).
  Proof.
    refine '(_, _).
    - intro h. apply (dne (merely (uniformly_near A B + uniformly_near A C))). intro n.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (uniformly_far (A := A) (B := B)
        (λ b ↦ n (ptr (Sum.inl b))))). intros [E [e p]].
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (uniformly_far (A := A) (B := C)
        (λ c ↦ n (ptr (Sum.inr c))))). intros [F [f q]].
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h _ (Uniformity.inter D e f))).
      intros [x [y [a [w t]]]]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [b|c].
      + apply p. apply ptr. exact (@Sig.pair _ _ x (y,(a,(b,t.1)))).
      + apply q. apply ptr. exact (@Sig.pair _ _ x (y,(a,(c,t.2)))).
    - intros h E e. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [p|q].
      + refine '(PropTrunc_rec prop_trunc_is_prop _ (p E e)). intros [x [y [a [b t]]]].
        apply ptr. exact (@Sig.pair _ _ x (y,(a,(ptr (Sum.inl b),t)))).
      + refine '(PropTrunc_rec prop_trunc_is_prop _ (q E e)). intros [x [y [a [c t]]]].
        apply ptr. exact (@Sig.pair _ _ x (y,(a,(ptr (Sum.inr c),t)))).
  Defined.

  Local Definition thick_far {E} (e : entourage D E) (A : Subset X) :
    uniformly_near A (complement (thickening E A)) → 0.
  Proof.
    intro h. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h E e)).
    intros [x [y [a [n t]]]]. apply n. apply ptr. exact (@Sig.pair _ _ x (a,t)).
  Defined.

  Definition uniform_proximity : Proximity X.
  Proof.
    refine 'Proximity.literal {| near := uniformly_near; empty_far := _; overlap := _;
      symmetric := _; additive := add_near; separate := _ |}.
    - intros A h. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h _ (Uniformity.whole D))).
      intros [x [y [a w]]]. exact a.
    - intros A B w E e. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [x [a b]].
      apply ptr. exact (@Sig.pair _ _ x (x,(a,(b,Uniformity.diagonal D e x)))).
    - intros A B h E e. refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ (Uniformity.inverse D e))).
      intros [x [y [a [b t]]]]. apply ptr. exact (@Sig.pair _ _ y (x,(b,(a,t)))).
    - intros A B n. refine '(PropTrunc_rec prop_trunc_is_prop _ (uniformly_far n)). intros [E [e k]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (symmetric_square e)). intros [G [g [r s]]].
      apply ptr. refine '(@Sig.pair _ _ (thickening G A) _). refine '(@Sig.pair _ _ (thickening G B) _).
      refine '(_,(thick_far g A,thick_far g B)). intros z w.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ w.1). intros [x [a p]].
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ w.2). intros [y [b q]].
      apply k. apply ptr. exact (@Sig.pair _ _ x (y,(a,(b,r x z y p (s y z q))))).
  Defined.

  Definition induced_proximity_topology (s : is_set X) (U : Subset X) :
    is_open (uniform_topology D) U ↔ is_open (proximity_topology uniform_proximity s) U.
  Proof.
    refine '(_, _).
    - intros u x a n. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (u x a)).
      intros [[E e] [b t]]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (n E e)).
      intros [y [z [p [k r]]]]. exact (k (t z (transport (λ w ↦ HProp.carrier (E (w,z))) p r))).
    - intros u x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (uniformly_far (u x a))). intros [E [e k]].
      refine '(basic_intro (balls D x) (E,e) (Uniformity.diagonal D e x) _).
      intros y b. apply (dne (U y)). intro n. apply k. apply ptr.
      exact (@Sig.pair _ _ x (y,(refl x,(n,b)))).
  Defined.
End Induced.

Definition uniform_proximity_map {X Y} {D : Uniformity X} {E : Uniformity Y} {f : X → Y}
  (c : uniformly_continuous D E f) : proximity_map (uniform_proximity D) (uniform_proximity E) f.
Proof.
  intros A B h V v. refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ (c V v))).
  intros [x [y [a [b t]]]]. apply ptr. exact (@Sig.pair _ _ (f x) (f y,
    (image_intro f A x a,(image_intro f B y b,t)))).
Defined.
