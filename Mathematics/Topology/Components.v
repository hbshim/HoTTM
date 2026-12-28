(** * Local connectedness and total disconnectedness *)
From HoTTM.Mathematics.Topology Require Export Connectedness Quotients.
Local Open Scope subset_scope.

Definition component_member {X} (s : is_set X) (T : Topology X) {A : Subset X} (x : X) (a : A x) :
  component_in T A x x :=
  component_intro (connected_singleton s T x) (A := A)
    (λ y p ↦ transport (λ t ↦ HProp.carrier (A t)) p⁻¹%_eq a) (x := x) (refl x) x (refl x).

Definition connected_inclusions {X} {T : Topology X} {A B : Subset X} (c : connected T A)
  (s : A ⊆ B) (r : B ⊆ A) : connected T B :=
  λ U V u v k d x y a b ↦ c U V u v (λ z t ↦ k z (s z t))
    (λ z w ↦ d z (s z w.1,w.2)) x y (r x a) (r y b).

(** Re-enter the small powerset when a component is an open or closed
    test or a witness in another component. *)
Definition component_set {X} (T : Topology X) (A : Subset X) (x : X) : Subset X :=
  λ y ↦ decided_truth (component_in T A x y) (lem _).
Definition component_spec {X} (T : Topology X) (A : Subset X) (x y : X) :
  component_set T A x y ↔ component_in T A x y := decided_truth_spec _ _.
Definition component_set_connected {X} (T : Topology X) (A : Subset X) (x : X) :
  connected T (component_set T A x) :=
  connected_inclusions (component_connected T A x) (λ y ↦ (component_spec T A x y).2)
    (λ y ↦ (component_spec T A x y).1).

Definition component_closed {X} (s : is_set X) (T : Topology X) (x : X) :
  closed T (component_set T full x).
Proof.
  pose (C := component_set T full x).
  assert (a : C x). { exact ((component_spec _ _ _ _).2 (component_member s T (A := full) x One.pt)). }
  apply ((closure_fixed T C).2). intros y w. apply ((component_spec T full x y).2).
  (** Only one extra point is needed in the small connected witness. *)
  assert (b : C ∪ singleton s y ⊆ closure T C).
  { intros z e. refine '(PropTrunc_rec (HProp.witness (closure T C z)) _ e). intros [u|p].
    - exact (closure_above T C z u).
    - exact (transport (λ t ↦ HProp.carrier (closure T C t)) p⁻¹%_eq w). }
  pose (k := connected_between (B := C ∪ singleton s y) (component_set_connected T full x) (λ _ u ↦ ptr (Sum.inl u)) b).
  exact (component_intro k (A := full) (λ _ _ ↦ One.pt)
    (x := x) (ptr (Sum.inl a)) y (ptr (Sum.inr (refl y)))).
Defined.

Definition component_transitive {X} {T : Topology X} {A : Subset X} {x y z}
  (a : component_in T A x y) (b : component_in T A y z) : component_in T A x z.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [B [c [s [u v]]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ b). intros [C [e [t [w r]]]].
  apply ptr. refine '(@Sig.pair _ _ (B ∪ C) _).
  refine '(connected_join c e (ptr (@Sig.pair _ _ y (v,w))),(_,(ptr (Sum.inl u),ptr (Sum.inr r)))).
  intros q m. refine '(PropTrunc_rec (HProp.witness (A q)) _ m). intros [i|i].
  - exact (s q i).
  - exact (t q i).
Defined.

Definition locally_connected {X} (T : Topology X) :=
  ∏ U, is_open T U → ∏ x, U x →
    exists_merely (λ V : Subset X ↦ connected T V × (neighborhood T x V × (V ⊆ U))).
Definition connected_im_kleinen {X} (T : Topology X) (x : X) :=
  ∏ U, is_open T U → U x → neighborhood T x (component_in T U x).

Definition locally_connected_component {X} {T : Topology X} (h : locally_connected T)
  {U : Subset X} (u : is_open T U) (x : X) : is_open T (component_set T U x).
Proof.
  apply (open_local T). intros y a. pose (b := (component_spec T U x y).1 a).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h U u y (component_below T U x y b))). intros [V [c [n s]]].
  refine '(neighborhood_upward (U := V) _ n). intros z t. apply ((component_spec T U x z).2).
  exact (component_transitive b (component_intro c s (neighborhood_point n) z t)).
Defined.

Definition clopen {X} (T : Topology X) (A : Subset X) := is_open T A × closed T A.

Definition component_clopen {X} (s : is_set X) {T : Topology X}
  (h : locally_connected T) (x : X) : clopen T (component_set T full x) :=
  (locally_connected_component h (open_full T) x,component_closed s T x).

Definition finitely_many_components {X} (s : is_set X) {T : Topology X}
  (k : compact_space T) (h : locally_connected T) :
  finite_subcover full (component_set T full).
Proof.
  apply (k X _ (λ x ↦ (component_clopen s h x).1)).
  intros x a. exact (union_intro _ x x ((component_spec T full x x).2 (component_member s T x a))).
Defined.

Definition locally_connected_of_components {X} (s : is_set X) (T : Topology X)
  (h : ∏ U, is_open T U → ∏ x, is_open T (component_set T U x)) : locally_connected T.
Proof.
  intros U u x a. apply ptr. refine '(@Sig.pair _ _ (component_set T U x) _).
  exact (component_set_connected T U x,(open_neighborhood T (h U u x)
    ((component_spec T U x x).2 (component_member s T x a)),
      λ y b ↦ component_below T U x y ((component_spec T U x y).1 b))).
Defined.

Definition locally_connected_of_kleinen {X} (s : is_set X) (T : Topology X)
  (h : ∏ x, connected_im_kleinen T x) : locally_connected T.
Proof.
  apply (locally_connected_of_components s T). intros U u x. apply (open_local T). intros y a.
  pose (b := (component_spec T U x y).1 a).
  refine '(neighborhood_upward (U := component_in T U y) _ (h y U u (component_below T U x y b))).
  intros z t. exact ((component_spec T U x z).2 (component_transitive b t)).
Defined.

Definition locally_connected_quotient {X Y} (s : is_set Y) {T : Topology X} {S : Topology Y}
  {f : X → Y} (q : is_quotient_map T S f) (l : locally_connected T) : locally_connected S.
Proof.
  apply (locally_connected_of_components s S). intros U u y. apply ((q.2 _).2).
  apply (open_local T). intros x a. pose (b := (component_spec S U y (f x)).1 a).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (l _ ((q.2 U).1 u) x (component_below S U y _ b))).
  intros [V [c [n t]]]. refine '(neighborhood_upward (U := V) _ n). intros z r.
  apply ((component_spec S U y _).2). apply (component_transitive b).
  exact (component_intro (connected_image (λ W ↦ (q.2 W).1) c) ((image_preimage f _ _).2 t)
    (image_intro f V x (neighborhood_point n)) _ (image_intro f V z r)).
Defined.

Definition zero_dimensional {X} (T : Topology X) :=
  ∏ U, is_open T U → ∏ x, U x → exists_merely (λ V : Subset X ↦ clopen T V × (V x × (V ⊆ U))).
Definition totally_disconnected {X} (T : Topology X) :=
  ∏ A, connected T A → ∏ x y, A x → A y → x = y.
Definition perfect {X} (s : is_set X) (T : Topology X) (A : Subset X) :=
  closed T A × (A ⊆ derived_set s T A).

Definition clopen_constant {X} {T : Topology X} {A V : Subset X}
  (c : connected T A) (v : clopen T V) {x} (a : A x) (b : V x) : A ⊆ V.
Proof.
  intros y e. apply (dne (V y)). intro n.
  refine '(c V _ v.1 v.2 _ (λ z w ↦ w.2.2 w.2.1) x y a e b n).
  intros z _. apply ptr. exact (lem (V z)).
Defined.

Definition zero_totally_disconnected {X} (s : is_set X) {T : Topology X}
  (h : zero_dimensional T) (k : t1 T) : totally_disconnected T.
Proof.
  intros A c x y a b. apply (dne (singleton s y x)). intro n.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (k x y n)). intros [U [u [w r]]].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h U u x w)). intros [V [v [e t]]].
  exact (r (t y (clopen_constant c v a e y b))).
Defined.

Definition totally_disconnected_product {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (k : ∏ j, totally_disconnected (S j)) : totally_disconnected (product_topology S).
Proof.
  intros A c x y a b. apply (funext_equiv x y). intro j.
  exact (k j _ (connected_image (projection_continuous S j) c) _ _ (image_intro _ A x a) (image_intro _ A y b)).
Defined.
