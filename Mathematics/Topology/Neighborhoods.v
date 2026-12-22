(** * Neighborhood systems and local bases *)
From HoTTM.Mathematics.Topology Require Export Operators Bases.
Local Open Scope subset_scope.

Definition set_neighborhood {X} (T : Topology X) (A N : Subset X) : HProp :=
  exists_merely (λ U : Subset X ↦ is_open T U × ((A ⊆ U) × (U ⊆ N))).

Definition neighborhood_of_subset {X} {T : Topology X} (I : InteriorOn T) (A N : Subset X) :
  set_neighborhood T A N ↔ (∏ x, A x → neighborhood T x N).
Proof.
  refine '(_, _).
  - intros n x a. refine '(PropTrunc_rec prop_trunc_is_prop _ n).
    intros [U [u [s t]]]. exact (local_intro u (s x a) t).
  - intro h. apply ptr. refine '(@Sig.pair _ _ (interior I N) _).
    refine '(interior_open I N, _). refine '(_, _).
    + intros x a. exact ((interior_spec I N x).2 (h x a)).
    + exact (interior_below I N).
Defined.

Definition is_neighborhood_base {X J} (T : Topology X) (x : X) (B : J → Subset X) :=
  (∏ i, B i x) × (∏ U, neighborhood T x U ↔ basic_neighborhood B x U).

Definition open_neighborhood_base {X} (T : Topology X) (x : X) :
  is_neighborhood_base T x (λ i : ∑ U : Subset X, is_open T U × U x ↦ i.1).
Proof.
  refine '((λ i : ∑ V : Subset X, is_open T V × V x ↦ i.2.2), _). intro U. refine '(_, _).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
    exact (basic_intro _ (@Sig.pair _ _ V (v,a)) a s).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [[V [v center]] [a s]].
    exact (local_intro v a s).
Defined.

Definition basis_at {X J} (B : J → Subset X) (x : X) (i : ∑ j, B j x) := B i.1.

Definition restrict_basic_neighborhood {X J} (B : J → Subset X) (x : X) (U : Subset X) :
  basic_neighborhood B x U ↔ basic_neighborhood (basis_at B x) x U.
Proof.
  refine '(_, _).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [i [a s]].
    exact (basic_intro (basis_at B x) (i,a) a s).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [[i b] [a s]].
    exact (basic_intro B i a s).
Defined.

Definition basis_iff_local_bases {X J} (T : Topology X) (B : J → Subset X) :
  is_basis T B ↔ (∏ x, is_neighborhood_base T x (basis_at B x)).
Proof.
  refine '(_, _).
  - intros b x. refine '((λ i : ∑ j, B j x ↦ i.2), _). intro U.
    pose (h := basis_neighborhood b x U). pose (k := restrict_basic_neighborhood B x U).
    exact (k.1 ∘ h.1,h.2 ∘ k.2).
  - intros h U. refine '(_, _).
    + intros o x a. exact ((restrict_basic_neighborhood B x U).2
        (((h x).2 U).1 (open_neighborhood T o a))).
    + intro o. apply (open_local T). intros x a.
      exact (((h x).2 U).2 ((restrict_basic_neighborhood B x U).1 (o x a))).
Defined.

Definition interiors_from_basis {X J} {T : Topology X} {B : J → Subset X}
  (base : is_basis T B) : InteriorOn T :=
  InteriorOn.literal {| interior := λ U x ↦ basic_neighborhood B x U;
     interior_spec := λ U x ↦ ((basis_neighborhood base x U).2,(basis_neighborhood base x U).1) |}.

Definition local_base_member {X J} {T : Topology X} {x : X} {B : J → Subset X}
  (base : is_neighborhood_base T x B) (i : J) : neighborhood T x (B i) :=
  (base.2 _).2 (basic_intro B i (base.1 i) (subset_refl _)).

Definition local_base_inhabited {X} {J : Type} {T : Topology X} {x : X} {B : J → Subset X}
  (base : is_neighborhood_base T x B) : PropTrunc J.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((base.2 full).1 (open_neighborhood T (open_full T) (x := x) One.pt))).
  intros [i w]. exact (ptr i).
Defined.

Definition local_base_meet {X J} {T : Topology X} {x : X} {B : J → Subset X}
  (base : is_neighborhood_base T x B) (i j : J) : basic_neighborhood B x (B i ∩ B j) :=
  (base.2 _).1 (neighborhood_meet T (local_base_member base i) (local_base_member base j)).

Definition local_base_locality {X} {J : X → Type} {T : Topology X} {B : ∏ x, J x → Subset X}
  (b : ∏ x, is_neighborhood_base T x (B x)) (x : X) (i : J x) :
  PropTrunc (∑ j : J x, ∏ y, B x j y → basic_neighborhood (B y) y (B x i)).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (neighborhood_local T (local_base_member (b x) i))).
  intros [V [n h]]. refine '(PropTrunc_rec prop_trunc_is_prop _ (((b x).2 V).1 n)). intros [j [a s]].
  apply ptr. refine '(@Sig.pair _ _ j _). intros y t. exact (((b y).2 _).1 (h y (s y t))).
Defined.

Definition interior_local_base {X J} {T : Topology X} (I : InteriorOn T) {x} {B : J → Subset X}
  (base : is_neighborhood_base T x B) (A : Subset X) :
  interior I A x ↔ basic_neighborhood B x A :=
  ((base.2 A).1 ∘ (interior_spec I A x).1,(interior_spec I A x).2 ∘ (base.2 A).2).

Definition closure_local_base {X J} {T : Topology X} (I : InteriorOn T) {x} {B : J → Subset X}
  (base : is_neighborhood_base T x B) (A : Subset X) :
  closure I A x ↔ (∏ i, ((B i ∩ A) ⊆ empty) → 0).
Proof.
  refine '(_, _).
  - intros c i. exact ((closure_neighborhood I A x).1 c (B i) (local_base_member base i)).
  - intros h c. refine '(PropTrunc_rec (HProp.witness empty_prop) _ ((interior_local_base I base _).1 c)).
    intros [i [_ s]]. exact (h i (λ y a ↦ s y a.1 a.2)).
Defined.

Definition open_local_base {X} {T : Topology X} {J : X → Type} {B : ∏ x, J x → Subset X}
  (base : ∏ x, is_neighborhood_base T x (B x)) (U : Subset X) :
  is_open T U ↔ (∏ x, U x → basic_neighborhood (B x) x U) :=
  (λ u x a ↦ ((base x).2 U).1 (open_neighborhood T u a),
   λ h ↦ open_local T U (λ x a ↦ ((base x).2 U).2 (h x a))).

Definition closed_local_base {X} {T : Topology X} {J : X → Type} {B : ∏ x, J x → Subset X}
  (b : ∏ x, is_neighborhood_base T x (B x)) (V : Subset X) :
  closed T V ↔ (∏ x, (V x → 0) → basic_neighborhood (B x) x (complement V)) :=
  open_local_base b (complement V).

Definition boundary_local_base {X J} {T : Topology X} (I : InteriorOn T) {x} {B : J → Subset X}
  (b : is_neighborhood_base T x B) (A : Subset X) :
  boundary I A x ↔ (∏ i, ((((B i ∩ A) ⊆ empty) → 0) × (((B i ∩ complement A) ⊆ empty) → 0))).
Proof.
  refine '(_, _).
  - intros w i. exact ((closure_local_base I b A).1 w.1 i,(closure_local_base I b _).1 w.2 i).
  - intro h. exact ((closure_local_base I b A).2 (λ i ↦ (h i).1),
      (closure_local_base I b _).2 (λ i ↦ (h i).2)).
Defined.

Section System.
  Context {X : Type} (N : X → Subset X → HProp).
  Context (whole : ∏ x, N x full)
    (up : ∏ x U V, (U ⊆ V) → N x U → N x V)
    (inter : ∏ x U V, N x U → N x V → N x (U ∩ V)).

  Definition topology_of_neighborhoods : Topology X.
  Proof.
    refine 'Topology.literal {| is_open := λ U ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : U x ↦ N x U));
      open_full := λ x _ ↦ whole x; open_meet := λ U V u v x a ↦ inter x U V (u x a.1) (v x a.2);
      open_local := _ |}.
    intros U l x a. refine '(local_rec (N x U) _ (l x a)). intros V v b s.
    exact (up x V U s (v x b)).
  Defined.

  Context (center : ∏ x U, N x U → U x)
    (locality : ∏ x U, N x U → PropTrunc (∑ V : Subset X, N x V × (∏ y, V y → N y U))).

  (** G represents the locus where U is a neighborhood. For small-valued
      systems take G U y = N y U. Decidable large systems also have such a G. *)
  Definition recovered_neighborhoods (G : Subset X → Subset X)
    (rep : ∏ U x, G U x ↔ N x U) (x : X) (U : Subset X) :
    neighborhood topology_of_neighborhoods x U ↔ N x U.
  Proof.
    refine '(_, _).
    - intro n. refine '(local_rec (N x U) _ n). intros V v a s. exact (up x V U s (v x a)).
    - intro n. assert (o : is_open topology_of_neighborhoods (G U)).
      { intros y b. refine '(PropTrunc_rec (HProp.witness (N y (G U))) _ (locality y U ((rep U y).1 b))).
        intros [V [v h]]. exact (up y V (G U) (λ z a ↦ (rep U z).2 (h z a)) v). }
      exact (local_intro o ((rep U x).2 n) (λ y b ↦ center y U ((rep U y).1 b))).
  Defined.
End System.

Section LocalBases.
  Context {X : Type} {J : X → Type} (B : ∏ x, J x → Subset X).
  Let N x U := basic_neighborhood (B x) x U.
  Context (inhabited : ∏ x, PropTrunc (J x)) (center : ∏ x i, B x i x)
    (inter : ∏ x i j, N x (B x i ∩ B x j))
    (locality : ∏ x i, PropTrunc (∑ j : J x, ∏ y, B x j y → N y (B x i))).

  Local Definition base_whole x : N x full :=
    PropTrunc_rec prop_trunc_is_prop (λ i ↦ basic_intro (B x) (U := full) i (center x i) (λ _ _ ↦ One.pt)) (inhabited x).
  Local Definition base_up x (U V : Subset X) (s : U ⊆ V) (n : N x U) : N x V.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [i [a t]].
    exact (basic_intro (B x) i a (λ y b ↦ s y (t y b))).
  Defined.
  Local Definition base_inter x (U V : Subset X) (u : N x U) (v : N x V) : N x (U ∩ V).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ u). intros [i [_ s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ v). intros [j [_ t]].
    exact (base_up x (B x i ∩ B x j) (U ∩ V) (λ y a ↦ (s y a.1,t y a.2)) (inter x i j)).
  Defined.
  Definition topology_of_local_base := topology_of_neighborhoods N base_whole base_up base_inter.
  Local Definition base_center x U (n : N x U) : U x.
  Proof. refine '(PropTrunc_rec (HProp.witness (U x)) _ n). intros [i [a s]]. exact (s x a). Defined.
  Local Definition base_locality x U (n : N x U) :
    PropTrunc (∑ V : Subset X, N x V × (∏ y, V y → N y U)).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [i [_ s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (locality x i)). intros [j h].
    apply ptr. refine '(@Sig.pair _ _ (B x j) (basic_intro (B x) j (center x j) (subset_refl _), _)).
    intros y b. exact (base_up y _ _ s (h y b)).
  Defined.
  Definition local_base_recovered_with (G : Subset X → Subset X) (rep : ∏ U y, G U y ↔ N y U)
    (x : X) : is_neighborhood_base topology_of_local_base x (B x) :=
    (center x, recovered_neighborhoods N base_whole base_up base_inter base_center base_locality G rep x).

  Definition local_base_recovered x : is_neighborhood_base topology_of_local_base x (B x) :=
    (center x, recovered_neighborhoods N base_whole base_up base_inter base_center base_locality
      (λ U y ↦ N y U) (λ _ _ ↦ (id _,id _)) x).
End LocalBases.

Definition coarser_iff_local_refinement {X} (T S : Topology X) {J K : X → Type}
  (B : ∏ x, J x → Subset X) (C : ∏ x, K x → Subset X)
  (b : ∏ x, is_neighborhood_base T x (B x)) (c : ∏ x, is_neighborhood_base S x (C x)) :
  coarser T S ↔ (∏ x i, basic_neighborhood (C x) x (B x i)).
Proof.
  refine '(_, _).
  - intros le x i. apply (((c x).2 _).1).
    pose (n := ((b x).2 _).2 (basic_intro (B x) i ((b x).1 i) (subset_refl _))).
    refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]]. exact (local_intro (le V v) a s).
  - intros h U u. apply (open_local S). intros x a.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (((b x).2 U).1 (open_neighborhood T u a))).
    intros [i [_ s]]. exact (neighborhood_upward s (((c x).2 _).2 (h x i))).
Defined.

Definition singleton {X} (s : is_set X) (x : X) : Subset X := λ y ↦ HProp.literal {| carrier := y = x; witness := s y x |}.
Definition derived_set {X} (s : is_set X) {T : Topology X} (I : InteriorOn T) (A : Subset X) : Subset X :=
  λ x ↦ closure I (A ∩ complement (singleton s x)) x.

Definition closure_derived {X} (s : is_set X) {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  closure I A = A ∪ derived_set s I A.
Proof.
  apply subset_ext.
  - intros x c. elim (lem (A x)) using Sum.Sum_rect.
    + intro a. exact (ptr (Sum.inl a)).
    + intro n. apply ptr. apply Sum.inr. refine '(closure_monotone I (A := A)
        (B := A ∩ complement (singleton s x)) _ x c).
      intros y a. refine '(a, _). intro p. exact (n (transport (λ z ↦ HProp.carrier (A z)) p a)).
  - intros x w. refine '(PropTrunc_rec (HProp.witness (closure I A x)) _ w). intros [a|b].
    + exact (closure_above I A x a).
    + exact (closure_monotone I (A := A ∩ complement (singleton s x)) (B := A) (λ _ z ↦ z.1) x b).
Defined.

