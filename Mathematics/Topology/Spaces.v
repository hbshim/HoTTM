(** * Open sets and neighborhoods *)
From HoTTM.Mathematics Require Export Subsets.
Local Open Scope subset_scope.

(** Some member of the family contains x and lies in U. The witness is
    truncated so a local cover never includes a choice of basic neighborhoods.
    A cover ranges over the powerset, hence p < j. Its witness and
    truncation can both live at j. The inclusion keeps its own instance
    when composing induced topologies. *)
Definition local_member@{x p q b j h +}
  {X : Type@{x}} (B : Subset@{x p} X → HProp@{b}) (U : Subset@{x q} X) (x : X) : HProp@{j} :=
  exists_merely@{j j j j h} (λ V : Subset X ↦ product@{j} (B V) (V x × (V ⊆ U))).

Definition local_intro {X} {B : Subset X → HProp} {U V : Subset X} {x : X}
  (v : B V) (a : V x) (s : V ⊆ U) : local_member B U x :=
  ptr (@Sig.pair _ (λ W : Subset X ↦ B W × (W x × (W ⊆ U))) V (v,(a,s))).

Definition local_rec {X} {B : Subset X → HProp} {U : Subset X} {x : X}
  (H : HProp) (k : ∏ V, B V → V x → (V ⊆ U) → H) : local_member B U x → H.
Proof.
  intro w. refine '(PropTrunc_rec (HProp.witness H) _ w). intros [V [v [a s]]].
  exact (k V v a s).
Defined.

(** The local cover axiom expresses closure under arbitrary unions whenever
    the union is represented by U. It imposes no bound on a cover's index. *)
(* Membership in this powerset has a fixed truth universe. Rechecking cumulative
   variance through the truncated local-cover field is expensive in rocq check. *)
Local Unset Polymorphic Inductive Cumulativity.
Structure Topology (X : Type) :=
  is_open : Subset X → HProp;
  open_full : is_open full;
  open_meet : ∏ U V, is_open U → is_open V → is_open (U ∩ V);
  open_local : ∏ U : Subset X, (∏ x, U x → local_member is_open U x) → is_open U.
Local Set Polymorphic Inductive Cumulativity.
Export Topology (Topology(..), is_open_pred, open_full_pred, open_meet_pred).
Notation is_open := Topology.is_open (only parsing).
Notation open_full := Topology.open_full (only parsing).
Notation open_meet := Topology.open_meet (only parsing).
Notation open_local := Topology.open_local (only parsing).
Arguments is_open {X} _ _.
Arguments open_full {X} _.
Arguments open_meet {X} _ {U V} _ _.
Arguments open_local {X} _ U _.

Structure TopologicalSpace :=
  carrier : Type;
  carrier_set : is_set carrier;
  topology : Topology carrier.
Export TopologicalSpace (TopologicalSpace(..)).
Notation topology := TopologicalSpace.topology (only parsing).

Definition coarser {X} (T S : Topology X) := ∏ U, is_open T U → is_open S U.
Definition topology_ext {X} (T S : Topology X) (f : coarser T S) (g : coarser S T) : T = S.
Proof.
  revert f g. elim T using Topology.Topology_rect. intros O a m l.
  elim S using Topology.Topology_rect. intros P b n k f g.
  assert (e : O = P).
  { exact (funext_equiv _ _ (λ U ↦ hprop_ext _ _ (f U,g U))). }
  clear f g. revert b n k. elim e using eq_dom_rect. intros b n k.
  assert (em : m = n).
  { exact (HProp.witness (forall_hprop (λ U ↦ forall_hprop (λ V ↦ forall_hprop
      (λ _ : O U ↦ forall_hprop (λ _ : O V ↦ O (U ∩ V)))))) m n). }
  assert (el : l = k).
  { exact (HProp.witness (forall_hprop (λ U : Subset X ↦ forall_hprop
      (λ _ : ∏ x, U x → local_member O U x ↦ O U))) l k). }
  exact (ap (λ t ↦ @Topology.literal X {| is_open := O; open_full := t; open_meet := m; open_local := l |}) (HProp.witness (O full) a b) ·
         ap (λ t ↦ @Topology.literal X {| is_open := O; open_full := b; open_meet := t; open_local := l |}) em · ap (λ new_open_local ↦ @Topology.literal X
           {| is_open := O;
              open_full := b;
              open_meet := n;
              open_local := new_open_local |}) el)%_eq.
Defined.

(** Arbitrary unions may have a large indexing type. A given small subset
    represents the union when its membership satisfies the pointwise formula. *)
Definition open_family_unions {X} (O : Subset X → HProp) :=
  ∏ (F : Subset X → HProp) (U : Subset X), (∏ V, F V → O V) →
    (∏ x, U x ↔ exists_merely (λ V : Subset X ↦ F V × V x)) → O U.

Definition open_family_of_topology {X} (T : Topology X) : open_family_unions (is_open T).
Proof.
  intros F U opens h. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((h x).1 a)). intros [V [i v]].
  exact (local_intro (U := U) (opens V i) v
    (λ y b ↦ (h y).2 (ptr (@Sig.pair _ (λ W : Subset X ↦ F W × W y) V (i,b))))).
Defined.

Definition topology_of_open_family {X} (O : Subset X → HProp) (whole : O full)
  (inter : ∏ U V, O U → O V → O (U ∩ V)) (unions : open_family_unions O) : Topology X.
Proof.
  refine 'Topology.literal {| is_open := O; open_full := whole; open_meet := inter; open_local := _ |}.
  intros U h. apply (unions (λ V ↦ and (O V) (V ⊆ U)) U (λ _ i ↦ i.1)). intro x. refine '(_, _).
  - intro a. refine '(PropTrunc_rec prop_trunc_is_prop _ (h x a)). intros [V [v [b s]]].
    exact (ptr (@Sig.pair _ (λ W : Subset X ↦ (O W × (W ⊆ U)) × W x) V ((v,s),b))).
  - intro a. refine '(PropTrunc_rec (HProp.witness (U x)) _ a). intros [V [[v s] b]]. exact (s x b).
Defined.

Definition closed {X} (T : Topology X) (A : Subset X) := is_open T (complement A).
Definition neighborhood {X} (T : Topology X) (x : X) (N : Subset X) :=
  local_member (is_open T) N x.

Definition open_neighborhood {X} (T : Topology X) {U : Subset X} (o : is_open T U)
  {x : X} (u : U x) : neighborhood T x U := local_intro o u (λ _ a ↦ a).

Definition neighborhood_point {X} {T : Topology X} {x : X} {U : Subset X} :
  neighborhood T x U → U x :=
  local_rec (U x) (λ V _ a s ↦ s x a).

Definition neighborhood_upward {X} {T : Topology X} {x : X} {U V : Subset X}
  (s : U ⊆ V) : neighborhood T x U → neighborhood T x V :=
  local_rec (neighborhood T x V) (λ G g a t ↦ local_intro g a (λ y u ↦ s y (t y u))).

Definition neighborhood_meet {X} (T : Topology X) {x : X} {U V : Subset X} :
  neighborhood T x U → neighborhood T x V → neighborhood T x (U ∩ V).
Proof.
  intros m n. refine '(PropTrunc_rec prop_trunc_is_prop _ m). intros [G [g [a s]]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [H [h [b t]]].
  exact (local_intro (U := U ∩ V) (open_meet T g h) (a,b) (λ y w ↦ (s y w.1,t y w.2))).
Defined.

Definition neighborhood_local {X} (T : Topology X) {x : X} {U : Subset X}
  (n : neighborhood T x U) :
  PropTrunc (∑ V : Subset X, neighborhood T x V × (∏ y, V y → neighborhood T y U)).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
  apply ptr. refine '(@Sig.pair _ _ V (_, _)).
  - exact (open_neighborhood T v a).
  - intros y b. exact (local_intro v b s).
Defined.

Definition open_iff_neighborhood {X} (T : Topology X) (U : Subset X) :
  is_open T U ↔ (∏ x, U x → neighborhood T x U) :=
  (λ o x a ↦ open_neighborhood T o a, open_local T U).

Definition open_empty {X} (T : Topology X) : is_open T empty :=
  open_local T empty (λ x ↦ Zero_rect (λ _ ↦ neighborhood T x empty)).

Definition open_union {X} {I : Type} (T : Topology X) (F : I → Subset X)
  (o : ∏ i, is_open T (F i)) : is_open T (indexed_union F) :=
  open_local T (indexed_union F) (λ x ↦ PropTrunc_rec prop_trunc_is_prop
    (λ w : ∑ i, F i x ↦ local_intro (x := x) (o w.1) w.2 (union_intro F w.1))).

Definition open_join {X} (T : Topology X) {U V : Subset X}
  (u : is_open T U) (v : is_open T V) : is_open T (U ∪ V).
Proof.
  apply (open_local T). intros x a. refine '(PropTrunc_rec prop_trunc_is_prop _ a).
  intros [b|b].
  - exact (local_intro (U := U ∪ V) u b (λ _ c ↦ ptr (Sum.inl c))).
  - exact (local_intro (U := U ∪ V) v b (λ _ c ↦ ptr (Sum.inr c))).
Defined.

Definition discrete (X : Type) : Topology X :=
  Topology.literal {| is_open := λ _ ↦ unit_prop; open_full := One.pt;
     open_meet := λ _ _ _ _ ↦ One.pt; open_local := λ _ _ ↦ One.pt |}.

Definition discrete_finest {X} (T : Topology X) : coarser T (discrete X) :=
  λ _ _ ↦ One.pt.

(** An indiscrete open containing one point contains every point. This
    presentation includes all unions of copies of the whole space. *)
Definition indiscrete (X : Type) : Topology X.
Proof.
  refine 'Topology.literal {| is_open := λ U ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : U x ↦
    forall_hprop (λ y ↦ U y))); open_full := λ _ _ _ ↦ One.pt;
    open_meet := λ U V a b x w y ↦ (a x w.1 y,b x w.2 y); open_local := _ |}.
  intros U cover x a y. refine '(PropTrunc_rec (HProp.witness (U y)) _ (cover x a)).
  intros [V [v [b s]]]. exact (s y (v x b y)).
Defined.

Definition indiscrete_coarsest {X} (T : Topology X) : coarser (indiscrete X) T :=
  λ U h ↦ open_local T U (λ x a ↦ local_intro (open_full T) One.pt (λ y _ ↦ h x a y)).

Definition indiscrete_classification {X} (U : Subset X) :
  is_open (indiscrete X) U ↔ merely ((U = empty) + (U = full)).
Proof.
  refine '(_, _).
  - intro o. elim (lem (exists_merely (λ x ↦ U x))) using Sum.Sum_rect.
    + intro w. apply ptr. apply Sum.inr. apply subset_ext.
      * exact (λ _ _ ↦ One.pt).
      * intros x _. refine '(PropTrunc_rec (HProp.witness (U x)) _ w). intros [y a]. exact (o y a x).
    + intro n. apply ptr. apply Sum.inl. apply subset_ext.
      * intros x a. exact (n (ptr (@Sig.pair _ (λ y ↦ HProp.carrier (U y)) x a))).
      * exact (λ _ ↦ initial_to _).
  - intro w. refine '(PropTrunc_rec (HProp.witness (is_open (indiscrete X) U)) _ w). intros [p|p].
    + exact (transport (λ V ↦ HProp.carrier (is_open (indiscrete X) V)) p⁻¹%_eq (open_empty _)).
    + exact (transport (λ V ↦ HProp.carrier (is_open (indiscrete X) V)) p⁻¹%_eq (open_full _)).
Defined.

Definition indiscrete_singleton_implies_lem
  (two_opens : ∏ U : Subset One, is_open (indiscrete One) U → merely ((U = empty) + (U = full))) : LEM.
Proof.
  intro P. pose (U := λ _ : One ↦ P).
  refine '(PropTrunc_rec (HProp.witness (decidability_prop P)) _ (two_opens U (λ _ a _ ↦ a))). intros [e|e].
  - apply Sum.inr. exact (transport (λ V ↦ HProp.carrier (V One.pt)) e).
  - apply Sum.inl. exact (transport (λ V ↦ HProp.carrier (V One.pt)) e⁻¹%_eq One.pt).
Defined.

