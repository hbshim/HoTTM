(** * Separation and uniqueness of limits *)
From HoTTM.Mathematics.Topology Require Export Sequences Products.
From HoTTM.Mathematics Require Import MapRelations SetsAndEmbeddings DependentSums.
Local Open Scope subset_scope.

Definition disjoint {X} (A B : Subset X) := (A ∩ B) ⊆ empty.
Definition distinguishes {X} (T : Topology X) (x y : X) :=
  exists_merely (λ U : Subset X ↦ is_open T U × (U x × (U y → 0))).
Definition t0 {X} (T : Topology X) :=
  ∏ x y, ((x = y) → 0) → merely (distinguishes T x y + distinguishes T y x).
Definition t1 {X} (T : Topology X) := ∏ x y, ((x = y) → 0) → distinguishes T x y.
Definition separates {X} (T : Topology X) (x y : X) :=
  exists_merely (λ U : Subset X ↦ ∑ V : Subset X, (is_open T U × U x) ×
    ((is_open T V × V y) × disjoint U V)).
Definition hausdorff {X} (T : Topology X) := ∏ x y, ((x = y) → 0) → separates T x y.

Definition t1_t0 {X} {T : Topology X} (s : t1 T) : t0 T :=
  λ x y n ↦ ptr (Sum.inl (s x y n)).
Definition hausdorff_t1 {X} {T : Topology X} (h : hausdorff T) : t1 T.
Proof.
  intros x y n. refine '(PropTrunc_rec prop_trunc_is_prop _ (h x y n)).
  intros [U [V [[u a] [[v b] d]]]]. apply ptr. refine '(@Sig.pair _ _ U _).
  exact (u,(a,λ c ↦ d y (c,b))).
Defined.

Definition t1_singletons {X} (s : is_set X) (T : Topology X) :
  t1 T ↔ (∏ x, closed T (singleton s x)).
Proof.
  refine '(_, _).
  - intros h y. apply (open_local T). intros x n.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h x y n)). intros [U [u [a b]]].
    exact (local_intro (U := complement (singleton s y)) u a
      (λ z c p ↦ b (transport (λ r ↦ HProp.carrier (U r)) p c))).
  - intros h x y n. apply ptr. refine '(@Sig.pair _ _ (complement (singleton s y)) _).
    exact (h y,(n,λ k ↦ k (refl _))).
Defined.

Definition t1_open_intersection {X} (s : is_set X) (T : Topology X) :
  t1 T ↔ (∏ (A : Subset X) x, (∏ U, is_open T U → (A ⊆ U) → U x) → A x).
Proof.
  refine '(_, _).
  - intros h A x c. apply (dne (A x)). intro n.
    refine '(c _ ((t1_singletons s T).1 h x) _ (refl _)).
    intros y a p. exact (n (transport (λ z ↦ HProp.carrier (A z)) p a)).
  - intros h x y n. apply (dne (distinguishes T x y)). intro k.
    apply n. refine '((h (singleton s x) y _)⁻¹%_eq).
    intros U u t. apply (dne (U y)). intro b. apply k. apply ptr.
    exact (@Sig.pair _ _ U (u,(t x (refl _),b))).
Defined.

Definition separate_preimage {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) {x y} (h : separates S (f x) (f y)) : separates T x y.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [U [V [[u a] [[v b] d]]]].
  apply ptr. refine '(@Sig.pair _ _ (preimage f U) _). refine '(@Sig.pair _ _ (preimage f V) _).
  exact ((c U u,a),((c V v,b),λ z ↦ d (f z))).
Defined.

Definition hausdorff_injection {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (inj : injective f) (h : hausdorff S) : hausdorff T :=
  λ x y n ↦ separate_preimage c (h _ _ (λ p ↦ n (inj x y p))).

Definition hausdorff_subspace {X} {T : Topology X} (h : hausdorff T) (A : Subset X) :
  hausdorff (subspace T A) :=
  hausdorff_injection (induced_continuous T _) (λ x y ↦
    Equiv.inverse (subtype_eq_equiv (λ z ↦ HProp.witness (A z)) x y)) h.

Definition hausdorff_product {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (s : ∏ j, is_set (Y j)) (h : ∏ j, hausdorff (S j)) : hausdorff (product_topology S).
Proof.
  intros x y n. apply (dne (separates (product_topology S) x y)). intro k. apply n. apply (funext_equiv x y).
  intro j. apply (dne (singleton (s j) (y j) (x j))). intro m. apply k.
  exact (separate_preimage (projection_continuous S j) (x := x) (y := y) (h j _ _ m)).
Defined.

Definition filter_unique {X} (s : is_set X) {T : Topology X} (h : hausdorff T)
  (F : Filter X) (x y : X) (a : filter_limit T F x) (b : filter_limit T F y) : x = y.
Proof.
  apply (dne (singleton s y x)). intro n. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (h x y n)).
  intros [U [V [[u e] [[v r] d]]]].
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (Filter.proper F
    (Filter.inter F (a _ (open_neighborhood T u e)) (b _ (open_neighborhood T v r))))).
  intros [z w]. exact (d z w).
Defined.

(** A limit in a Hausdorff set is unique even as a dependent pair.
    Consequently a merely convergent filter supplies an actual point. *)
Definition hausdorff_limit {X} (s : is_set X) {T : Topology X} (h : hausdorff T)
  (F : Filter X) : exists_merely (filter_limit T F) → ∑ x, filter_limit T F x.
Proof.
  refine '(PropTrunc_rec _ (id _)).
  apply disjoint_sigma_is_prop.
  - intro x. exact (prop_valued_pi_is_prop (λ U ↦
      prop_valued_pi_is_prop (λ _ ↦ HProp.witness (belongs F U)))).
  - exact (filter_unique s h F).
Defined.

(** @math [7.3.40] A Hausdorff space separates distinct candidates for a limit. *)
Definition net_unique {X} (s : is_set X) {T : Topology X} (h : hausdorff T)
  {J} (D : Direction J) (p : J → X) (x y : X) :
  net_limit T D p x → net_limit T D p y → x = y := filter_unique s h (tail_filter D p) x y.

Definition hausdorff_of_filter_unique {X} (T : Topology X)
  (u : ∏ F x y, filter_limit T F x → filter_limit T F y → x = y) : hausdorff T.
Proof.
  intros x y n. apply (dne (separates T x y)). intro k.
  pose (N := neighborhood_filter T y).
  assert (c : filter_cluster T N x).
  { intros U a V b. apply (dne (meets U V)). intro m.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ a). intros [G [g [p s]]].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ b). intros [H [r [q t]]].
    apply k. apply ptr. refine '(@Sig.pair _ _ G _). refine '(@Sig.pair _ _ H _).
    refine '((g,p),((r,q),_)). intros z w. apply m. apply ptr. exact (@Sig.pair _ _ z (s z w.1,t z w.2)). }
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((filter_cluster_iff T N x).1 c)).
  intros [F [a b]]. exact (n (u F x y b a)).
Defined.

Definition hausdorff_of_net_unique {X} (T : Topology X)
  (u : ∏ J (D : Direction J) p x y, net_limit T D p x → net_limit T D p y → x = y) :
  hausdorff T :=
  hausdorff_of_filter_unique T (λ F x y a b ↦ u _ _ _ x y
    ((sampled_limit F T x).1 a) ((sampled_limit F T y).1 b)).

Definition equalizer {X Y} (s : is_set Y) (f g : X → Y) : Subset X :=
  λ x ↦ singleton s (g x) (f x).

Definition equalizer_closed {X Y} (s : is_set Y) {T : Topology X} {S : Topology Y}
  (h : hausdorff S) {f g : X → Y} (c : continuous T S f) (d : continuous T S g) :
  closed T (equalizer s f g).
Proof.
  apply (open_local T). intros x n. refine '(PropTrunc_rec prop_trunc_is_prop _ (h _ _ n)).
  intros [U [V [[u a] [[v b] e]]]]. refine '(local_intro (U := complement (equalizer s f g))
    (open_meet T (c U u) (d V v)) (a,b) _). intros y w p.
  exact (e _ (transport (λ z ↦ HProp.carrier (U z)) p w.1,w.2)).
Defined.

Definition dense {X} (T : Topology X) (A : Subset X) := ∏ x, closure T A x.

(** @math [7.3.50] Continuous maps into a Hausdorff space agree everywhere if they agree on a dense subset. *)
Definition dense_agreement {X Y} (s : is_set Y) {T : Topology X} {S : Topology Y}
  (h : hausdorff S) {f g : X → Y} (c : continuous T S f) (d : continuous T S g)
  {A : Subset X} (a : dense T A) (agree : ∏ x, A x → f x = g x) : f = g :=
  funext_equiv f g (λ x ↦ a x _ (equalizer_closed s h c d) agree).

Definition kernel_pair {X Y} (s : is_set Y) (f : X → Y) : Subset (X × X) :=
  equalizer s (λ z ↦ f z.1) (λ z ↦ f z.2).

Definition kernel_pair_closed {X Y} (s : is_set Y) {T : Topology X} {S : Topology Y}
  (h : hausdorff S) {f : X → Y} (c : continuous T S f) : closed (binary_product T T) (kernel_pair s f).
Proof.
  pose (p := (binary_product_universal T T (binary_product T T) (id _)).1 (continuous_id _)).
  exact (equalizer_closed s h (continuous_compose p.1 c) (continuous_compose p.2 c)).
Defined.

Definition hausdorff_of_closed_kernel {X Y} (s : is_set Y) {T : Topology X} {S : Topology Y}
  {f : X → Y} (onto : surjective f) (o : open_map T S f)
  (k : closed (binary_product T T) (kernel_pair s f)) : hausdorff S.
Proof.
  intros y z n. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [a e].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (onto z)). intros [b r].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k (a,b) (λ p ↦ n (e⁻¹ · p · r)%_eq))).
  intros [[[U u] [V v]] [w t]]. apply ptr.
  refine '(@Sig.pair _ _ (direct_image f U) _). refine '(@Sig.pair _ _ (direct_image f V) _).
  refine '(((o U u,_)),((o V v,_),_)).
  - exact (ptr {| Fiber.point := (a,w.1); Fiber.eq := e |}).
  - exact (ptr {| Fiber.point := (b,w.2); Fiber.eq := r |}).
  - intros l d. refine '(PropTrunc_rec (HProp.witness empty_prop) _ d.1). intros [[i p] m].
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ d.2). intros [[j q] g].
    exact (t (i,j) (p,q) (m · g⁻¹)%_eq).
Defined.
