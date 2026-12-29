(** * Connected subsets and components *)
From HoTTM.Mathematics.Topology Require Export CompactSubsets.
Local Open Scope subset_scope.

(** Test a subset directly by pairs of ambient open sets. The two traces
    must cover it and be disjoint on it. Neither trace needs a chosen point. *)
Definition connected {X} (T : Topology X) (A : Subset X) :=
  ∏ U V, is_open T U → is_open T V → (A ⊆ U ∪ V) → disjoint A (U ∩ V) →
    ∏ x y, A x → A y → U x → V y → 0.
Definition connected_space {X} (T : Topology X) := connected T full.
Definition mutually_separated {X} (T : Topology X) (A B : Subset X) :=
  disjoint A (closure T B) × disjoint B (closure T A).

Definition connected_singleton {X} (s : is_set X) (T : Topology X) (x : X) :
  connected T (singleton s x) :=
  λ U V _ _ _ d y z e p a b ↦ d x (refl x,
    (transport (λ t ↦ HProp.carrier (U t)) e a,transport (λ t ↦ HProp.carrier (V t)) p b)).

(** @math [7.4.50] A continuous map preserves connectedness. *)
Definition connected_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) {A : Subset X} (a : connected T A) : connected S (direct_image f A).
Proof.
  intros U V u v h d x y p q b e.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ p). intros [[i r] l].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ q). intros [[j t] m].
  exact (a _ _ (c U u) (c V v) (λ z w ↦ h _ (image_intro f A z w))
    (λ z w ↦ d _ (image_intro f A z w.1,w.2)) i j r t
    (transport (λ z ↦ HProp.carrier (U z)) l⁻¹%_eq b)
    (transport (λ z ↦ HProp.carrier (V z)) m⁻¹%_eq e)).
Defined.

Definition connected_subspace {X} (T : Topology X) (A : Subset X) :
  connected T A ↔ connected_space (subspace T A).
Proof.
  refine '(_, _).
  - intros c U V u v h d x y _ _ a b.
    pose (I := classical_interiors T).
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((relative_open_trace T A I _).1 u)). intros [G [g p]].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((relative_open_trace T A I _).1 v)). intros [H [l q]].
    refine '(c G H g l _ _ x.1 y.1 x.2 y.2 (mem_eq p⁻¹%_eq x a) (mem_eq q⁻¹%_eq y b)).
    + intros z w. refine '(PropTrunc_rec prop_trunc_is_prop _ (h (z,w) One.pt)). intros [e|e].
      * exact (ptr (Sum.inl (mem_eq p⁻¹%_eq (z,w) e))).
      * exact (ptr (Sum.inr (mem_eq q⁻¹%_eq (z,w) e))).
    + intros z w. exact (d (z,w.1) (One.pt,(mem_eq p (z,w.1) w.2.1,mem_eq q (z,w.1) w.2.2))).
  - intros c U V u v h d x y a b e r. pose (f := @Sig.pr1 X (λ z ↦ HProp.carrier (A z))).
    exact (c _ _ (induced_continuous T f U u) (induced_continuous T f V v)
      (λ z _ ↦ h _ z.2) (λ z w ↦ d _ (z.2,w.2)) (x,a) (y,b) One.pt One.pt e r).
Defined.

Definition connected_between {X} {T : Topology X} {A B : Subset X}
  (c : connected T A) (s : A ⊆ B) (t : B ⊆ closure T A) : connected T B.
Proof.
  intros U V u v h d x y a b e r.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((closure_meets T _ x).1 (t x a) _
    (open_neighborhood T u e))). intros [i [p f]].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((closure_meets T _ y).1 (t y b) _
    (open_neighborhood T v r))). intros [j [q g]].
  exact (c U V u v (λ z w ↦ h z (s z w)) (λ z w ↦ d z (s z w.1,w.2)) i j f g p q).
Defined.

(** @math [7.4.60] Passing to the closure preserves connectedness. *)
Definition connected_closure {X} {T : Topology X} {A : Subset X} (c : connected T A) :
  connected T (closure T A) := connected_between c (closure_above T _) (subset_refl _).

Definition connected_union {X J} {T : Topology X} (B : J → Subset X)
  (c : ∏ j, connected T (B j)) (z : X) (a : ∏ j, B j z) : connected T (indexed_union B).
Proof.
  intros U V u v h d x y b e p q.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ b). intros [i r].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ e). intros [j t].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h z (union_intro B i z (a i)))). intros [l|l].
  - exact (c j U V u v (λ w g ↦ h w (union_intro B j w g))
      (λ w g ↦ d w (union_intro B j w g.1,g.2)) z y (a j) t l q).
  - exact (c i U V u v (λ w g ↦ h w (union_intro B i w g))
      (λ w g ↦ d w (union_intro B i w g.1,g.2)) x z r (a i) p l).
Defined.

Definition connected_join {X} {T : Topology X} {A B : Subset X}
  (a : connected T A) (b : connected T B) (m : meets A B) : connected T (A ∪ B).
Proof.
  intros U V u v s d x y p q t w.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ m). intros [z [i j]].
  assert (same : ∏ C : Subset _, connected T C → (C ⊆ A ∪ B) →
    ∏ r l, C r → C l → U r → V l → 0).
  { intros C c k. exact (c U V u v (λ r e ↦ s r (k r e)) (λ r e ↦ d r (k r e.1,e.2))). }
  pose (f := same A a (λ _ e ↦ ptr (Sum.inl e))).
  pose (g := same B b (λ _ e ↦ ptr (Sum.inr e))).
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (s z (ptr (Sum.inl i)))). intros [h|h].
  - refine '(PropTrunc_rec (HProp.witness empty_prop) _ q). intros [r|r].
    + exact (f z y i r h w).
    + exact (g z y j r h w).
  - refine '(PropTrunc_rec (HProp.witness empty_prop) _ p). intros [r|r].
    + exact (f x z r i t h).
    + exact (g x z r j t h).
Defined.

Definition connected_separated {X} {T : Topology X} {A B E : Subset X}
  (c : connected T E) (d : mutually_separated T A B) (s : E ⊆ A ∪ B) :
  (E ⊆ A) + (E ⊆ B).
Proof.
  pose (I := classical_interiors T). pose (U := small_interior I (complement B)).
  pose (V := small_interior I (complement A)).
  assert (u : A ⊆ U).
  { intros x a. exact ((interior_spec I _ x).2 (exterior_of_not_closure (T := T) (A := B)
      (x := x) (λ p ↦ d.1 x (a,p)))). }
  assert (v : B ⊆ V).
  { intros x b. exact ((interior_spec I _ x).2 (exterior_of_not_closure (T := T) (A := A)
      (x := x) (λ p ↦ d.2 x (b,p)))). }
  assert (h : E ⊆ U ∪ V).
  { intros x e. refine '(PropTrunc_rec prop_trunc_is_prop _ (s x e)). intros [a|b].
    exact (ptr (Sum.inl (u _ a))). exact (ptr (Sum.inr (v _ b))). }
  assert (m : disjoint E (U ∩ V)).
  { intros x w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (s x w.1)). intros [a|b].
    exact (small_interior_below I (complement A) _ w.2.2 a).
    exact (small_interior_below I (complement B) _ w.2.1 b). }
  elim (lem (E ⊆ A)) using Sum.Sum_rect.
  - exact Sum.inl.
  - intro n. apply Sum.inr. intros x e. refine '(PropTrunc_rec (HProp.witness (B x)) _ (s x e)). intros [a|b].
    + apply initial_to. apply n. intros y f. refine '(PropTrunc_rec (HProp.witness (A y)) _ (s y f)). intros [r|t].
      * exact r.
      * exact (initial_to _ (c U V (interior_open I _) (interior_open I _) h m x y e f (u x a) (v y t))).
    + exact b.
Defined.

(** The union of the connected subsets of A through x can be large. *)
Definition component_in {X} (T : Topology X) (A : Subset X) (x : X) : Subset X :=
  λ y ↦ exists_merely (λ B : Subset X ↦ connected T B × ((B ⊆ A) × (B x × B y))).
Definition component {X} (T : Topology X) := component_in T full.

Definition component_intro {X} {T : Topology X} {A B : Subset X} {x}
  (c : connected T B) (s : B ⊆ A) (a : B x) : B ⊆ component_in T A x.
Proof. intros y b. apply ptr. exact (@Sig.pair _ _ B (c,(s,(a,b)))). Defined.

Definition component_below {X} (T : Topology X) (A : Subset X) (x : X) : component_in T A x ⊆ A.
Proof.
  intros y e. refine '(PropTrunc_rec (HProp.witness (A y)) _ e). intros [B [c [s [a b]]]]. exact (s y b).
Defined.

Definition component_connected {X} (T : Topology X) (A : Subset X) (x : X) :
  connected T (component_in T A x).
Proof.
  intros U V u v h d y z a b p q.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ a). intros [B [l [s [e r]]]].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ b). intros [C [k [t [f g]]]].
  pose (i := component_intro l s e). pose (j := component_intro k t f).
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h x (i x e))). intros [m|m].
  - exact (k U V u v (λ w n ↦ h w (j w n)) (λ w n ↦ d w (j w n.1,n.2)) x z f g m q).
  - exact (l U V u v (λ w n ↦ h w (i w n)) (λ w n ↦ d w (i w n.1,n.2)) y x r e p m).
Defined.

(** * Connected products

    A clopen part containing z is stable under changing a single
    coordinate. To meet a basic neighborhood of y, change just the
    finitely many coordinates mentioned by its cylinders. There is no
    need to enumerate the index set or to choose points in the factors. *)
Section ConnectedProducts.
  Context {J : Type} {Y : J → Type} (S : ∏ j, Topology (Y j)) (s : is_set J).
  Let P := ∏ j, Y j.
  Let T := product_topology S.
  Let dec (j i : J) := lem HProp.literal {| carrier := j = i; witness := s j i |}.
  Let change_at (j : J) (z : P) := coordinate_update j (dec j) z.
  Let B := initial_subbasis S (λ j (z : P) ↦ z j).

  Local Definition agree_more (y z t : P) := ∏ j, z j = y j → t j = y j.

  Local Definition hit_cylinders (U : Subset P)
    (stable : ∏ j z, U z → ∏ v, U (change_at j z v)) (y : P) (m : FiniteMeet _)
    (b : finite_meet B m y) (z : P) (a : U z) :
    ∑ t, U t × (agree_more y z t × (∏ w, agree_more y t w → finite_meet B m w)).
  Proof.
    revert b z a. elim m using FiniteMeet_rect.
    - intros _ z a. exact (@Sig.pair _ _ z (a,((λ _ ↦ id _),λ _ _ ↦ One.pt))).
    - intros [j [G g]] b z a.
      refine '(@Sig.pair _ _ (change_at j z (y j)) (stable j z a _,_)). refine '(_, _).
      + intros i e. unfold change_at, coordinate_update. elim (dec j i) using Sum.Sum_rect.
        * intro p. exact (apd y p).
        * intro n. exact e.
      + intros w r. exact (transport (λ v ↦ HProp.carrier (G v))
          (r j (coordinate_update_at j s (dec j) z (y j)))⁻¹%_eq b).
    - intros l p r q b z a.
      pose (u := p b.1 z a). pose (v := q b.2 u.1 u.2.1).
      refine '(@Sig.pair _ _ v.1 (v.2.1,_)). refine '(_, _).
      + exact (λ j e ↦ v.2.2.1 j (u.2.2.1 j e)).
      + intros w h. exact (u.2.2.2 w (λ j e ↦ h j (v.2.2.1 j e)),v.2.2.2 w h).
  Defined.

  Definition connected_product (c : ∏ j, connected_space (S j)) : connected_space T.
  Proof.
    intros U V u v h d x y _ _ a b.
    assert (stable : ∏ j z, U z → ∏ r, U (change_at j z r)).
    { intros j z t r. pose (f := change_at j z). pose (k := change_coordinate S j (dec j) z).
      refine '(PropTrunc_rec (HProp.witness (U (f r))) _ (h (f r) One.pt)). intros [w|w].
      - exact w.
      - refine '(initial_to _ (c j (preimage f U) (preimage f V) (k U u) (k V v)
          (λ i ↦ h (f i)) (λ i ↦ d (f i)) (z j) r One.pt One.pt _ w)).
        exact (transport (λ p ↦ HProp.carrier (U p)) (coordinate_update_original j (dec j) z)⁻¹%_eq t). }
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (v y b)). intros [m [e l]].
    pose (w := hit_cylinders U stable y m e x a).
    exact (d w.1 (One.pt,(w.2.1,l w.1 (w.2.2.2 w.1 (λ _ ↦ id _))))).
  Defined.
End ConnectedProducts.
