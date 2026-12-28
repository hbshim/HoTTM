(** * Nearness, strong inclusion and proximity maps *)
From HoTTM.Mathematics.Topology Require Export Completeness.
Local Open Scope subset_scope.

(** Reflexivity is expressed on intersecting subsets, equivalently on
    points together with monotonicity. Separation is an extra condition. *)
Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive Proximity (X : Type) :=
  near : Subset X → Subset X → HProp;
  empty_far : ∏ A, near empty A → 0;
  overlap : ∏ A B, meets A B → near A B;
  symmetric : ∏ A B, near A B → near B A;
  additive : ∏ A B C, near A (B ∪ C) ↔ merely (near A B + near A C);
  separate : ∏ A B, (near A B → 0) → exists_merely (λ U : Subset X ↦ ∑ V : Subset X,
    disjoint U V × ((near A (complement U) → 0) × (near B (complement V) → 0))).
Local Set Polymorphic Inductive Cumulativity.
Export Proximity (Proximity(..)).
Arguments Proximity.near {X} _ _ _.
Arguments Proximity.empty_far {X} _ _ _.
Arguments Proximity.overlap {X} _ _ _ _.
Arguments Proximity.symmetric {X} _ {A B} _.
Arguments Proximity.additive {X} _ _ _ _.
Arguments Proximity.separate {X} _ _ _ _.
Notation near := Proximity.near (only parsing).

Definition strong_inclusion {X} (D : Proximity X) (A B : Subset X) := ¬ (near D A (complement B)).
Definition proximity_separated {X} (s : is_set X) (D : Proximity X) :=
  ∏ x y, near D (singleton s x) (singleton s y) → x = y.

Section Nearness.
  Context {X : Type} (D : Proximity X).
  Definition near_up_right {A B C} (s : B ⊆ C) (p : near D A B) : near D A C.
  Proof.
    assert (e : B ∪ C = C).
    { apply subset_ext.
      - intros x a. refine '(PropTrunc_rec (HProp.witness (C x)) _ a). intros [b|c]. exact (s x b). exact c.
      - exact (λ _ c ↦ ptr (Sum.inr c)). }
    exact (transport (λ V ↦ HProp.carrier (near D A V)) e
      ((Proximity.additive D A B C).2 (ptr (Sum.inl p)))).
  Defined.
  Definition near_up {A B C E} (s : A ⊆ C) (t : B ⊆ E) (p : near D A B) : near D C E :=
    near_up_right t (Proximity.symmetric D (near_up_right s (Proximity.symmetric D p))).
  Definition strong_below {A B} (p : strong_inclusion D A B) : A ⊆ B.
  Proof.
    intros x a. apply (dne (B x)). intro b. apply p. apply (Proximity.overlap D).
    apply ptr. exact (@Sig.pair _ _ x (a,b)).
  Defined.
  Definition strong_up {A B C} (p : strong_inclusion D A B) (s : B ⊆ C) : strong_inclusion D A C :=
    λ n ↦ p (near_up_right (complement_reverse s) n).

  Definition strong_interpolate {A B} (p : strong_inclusion D A B) :
    exists_merely (λ V ↦ strong_inclusion D A V × strong_inclusion D V B).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Proximity.separate D A (complement B) p)).
    intros [U [V [d [a b]]]]. apply ptr. refine '(@Sig.pair _ _ U _). refine '(a,_). intro n.
    exact (b (near_up_right (B := U) (C := complement V) (λ x w e ↦ d x (w,e)) (Proximity.symmetric D n))).
  Defined.

  Definition strong_meet {A B C} (p : strong_inclusion D A B) (q : strong_inclusion D A C) :
    strong_inclusion D A (B ∩ C).
  Proof.
    intro n. refine '(PropTrunc_rec (HProp.witness empty_prop) _
      ((Proximity.additive D A _ _).1 (near_up_right (mem_eq (not_meet B C)) n))).
    intros [b|c]. exact (p b). exact (q c).
  Defined.

  Context (s : is_set X).
  Definition proximity_topology : Topology X.
  Proof.
    refine '(topology_of_neighborhoods (λ x ↦ strong_inclusion D (singleton s x)) _ _ _).
    - intros x n. exact (Proximity.empty_far D _ (Proximity.symmetric D (near_up_right (mem_eq not_full) n))).
    - intros x U V t p. exact (strong_up p t).
    - intros x U V a b. exact (strong_meet a b).
  Defined.

  Definition proximity_neighborhood (x : X) (U : Subset X) :
    neighborhood proximity_topology x U ↔ strong_inclusion D (singleton s x) U.
  Proof.
    refine '(_, _).
    - intro n. refine '(PropTrunc_rec (HProp.witness (strong_inclusion D (singleton s x) U)) _ n).
      intros [V [v [a t]]]. exact (strong_up (v x a) t).
    - intro p. pose (G := λ y ↦ decided_truth (strong_inclusion D (singleton s y) U) (lem _)).
      assert (k : ∏ y, G y ↔ strong_inclusion D (singleton s y) U).
      { intro y. exact (decided_truth_spec _ _). }
      assert (g : is_open proximity_topology G).
      { intros y b. refine '(PropTrunc_rec (HProp.witness (strong_inclusion D (singleton s y) G)) _
          (strong_interpolate ((k y).1 b))). intros [V [v t]]. refine '(strong_up v _).
        intros z a. apply ((k z).2). intro n. apply t.
        exact (near_up (A := singleton s z) (λ w e ↦ transport (λ r ↦ HProp.carrier (V r)) e⁻¹%_eq a)
          (subset_refl _) n). }
      exact (local_intro (U := U) g ((k x).2 p) (λ y a ↦ strong_below ((k y).1 a) y (refl _))).
  Defined.

  Definition proximity_closure (A : Subset X) (x : X) :
    closure proximity_topology A x ↔ near D (singleton s x) A.
  Proof.
    refine '(_, _).
    - intro c. apply (dne (near D (singleton s x) A)). intro n.
      apply ((closure_negative proximity_topology A x).1 c). apply ((proximity_neighborhood x _).2).
      intro b. exact (n (near_up_right (mem_eq (complement_involution A)) b)).
    - intro h. apply ((closure_negative proximity_topology _ x).2). intro n.
      exact ((proximity_neighborhood x _).1 n (near_up_right (A := singleton s x) (B := A)
        (C := complement (complement A)) (λ _ ↦ double_negation_intro) h)).
  Defined.
End Nearness.

Definition proximity_map {X Y} (D : Proximity X) (E : Proximity Y) (f : X → Y) :=
  ∏ A B, near D A B → near E (direct_image f A) (direct_image f B).

Definition proximity_preimages {X Y} {D : Proximity X} {E : Proximity Y} {f : X → Y}
  (p : proximity_map D E f) {A B} (s : strong_inclusion E A B) :
  strong_inclusion D (preimage f A) (preimage f B) :=
  λ n ↦ s (near_up E ((image_preimage f (preimage f A) A).2 (subset_refl _))
    ((image_preimage f (preimage f (complement B)) (complement B)).2 (subset_refl _)) (p _ _ n)).

Definition proximity_continuous {X Y} (s : is_set X) (t : is_set Y)
  {D : Proximity X} {E : Proximity Y} {f : X → Y} (p : proximity_map D E f) :
  continuous (proximity_topology D s) (proximity_topology E t) f.
Proof.
  intros U u x a n. apply (proximity_preimages p (u (f x) a)).
  exact (near_up D (A := singleton s x) (C := preimage f (singleton t (f x))) (λ y e ↦ ap f e) (subset_refl _) n).
Defined.

Definition proximity_cover {X J} (D : Proximity X) (U : J → Subset X) :=
  exists_merely (λ V : J → Subset X ↦ cover V × (∏ i, strong_inclusion D (V i) (U i))).
