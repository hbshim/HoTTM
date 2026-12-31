(** * Bases and generated topologies *)
From HoTTM.Mathematics.Topology Require Export Spaces.
Local Open Scope subset_scope.

Definition basic_neighborhood {X J} (B : J → Subset X) (x : X) (U : Subset X) : HProp :=
  exists_merely (λ i ↦ B i x × (B i ⊆ U)).

Definition basic_intro {X J} (B : J → Subset X) {x : X} {U : Subset X}
  (i : J) (a : B i x) (s : B i ⊆ U) : basic_neighborhood B x U :=
  ptr (@Sig.pair _ (λ j ↦ B j x × (B j ⊆ U)) i (a,s)).

Definition basic_open {X J} (B : J → Subset X) (U : Subset X) : HProp :=
  forall_hprop (λ x ↦ forall_hprop (λ _ : U x ↦ basic_neighborhood B x U)).

Definition is_basis {X J} (T : Topology X) (B : J → Subset X) :=
  ∏ U, is_open T U ↔ basic_open B U.

Definition union_of_basic_subsets {X J} (B : J → Subset X) (U : Subset X) :=
  indexed_union (λ i : ∑ j, B j ⊆ U ↦ B i.1).

Definition basic_union_spec {X J} (B : J → Subset X) (U : Subset X) (x : X) :
  basic_neighborhood B x U ↔ union_of_basic_subsets B U x.
Proof.
  refine '(_, _).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [j [a s]].
    exact (union_intro (λ i : ∑ k, B k ⊆ U ↦ B i.1) (j,s) x a).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [[j s] a]. exact (basic_intro B j a s).
Defined.

Definition basis_union {X J} {T : Topology X} {B : J → Subset X} (base : is_basis T B) (U : Subset X) :
  is_open T U ↔ (∏ x, U x ↔ union_of_basic_subsets B U x).
Proof.
  refine '(_, _).
  - intros o x. refine '(_, _).
    + intro a. exact ((basic_union_spec B U x).1 ((base U).1 o x a)).
    + exact (union_least (λ i : ∑ j, B j ⊆ U ↦ B i.1) U (λ i ↦ i.2) x).
  - intro h. apply ((base U).2). intros x a. exact ((basic_union_spec B U x).2 ((h x).1 a)).
Defined.

Definition member_basic_open {X J} (B : J → Subset X) (i : J) : basic_open B (B i) :=
  λ x a ↦ basic_intro B i a (subset_refl _).

Definition basis_member_open {X J} {T : Topology X} {B : J → Subset X}
  (base : is_basis T B) (i : J) := (base (B i)).2 (member_basic_open B i).

Section Generate.
  Context {X J : Type} (B : J → Subset X).
  Context (cover : ∏ x, exists_merely (λ i ↦ B i x))
    (refine_meet : ∏ i j x, B i x → B j x → basic_neighborhood B x (B i ∩ B j)).

  (** @math [7.1.10] Declare unions of basic opens to be open under the basis laws. *)
  Definition basis_topology : Topology X.
  Proof.
    refine 'Topology.literal {| is_open := basic_open B; open_full := _; open_meet := _; open_local := _ |}.
    - intros x _. refine '(PropTrunc_rec prop_trunc_is_prop _ (cover x)).
      intros [i a]. exact (basic_intro B (U := full) i a (λ _ _ ↦ One.pt)).
    - intros U V u v x a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (u x a.1)). intros [i [b s]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (v x a.2)). intros [j [c t]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (refine_meet i j x b c)). intros [k [e r]].
      exact (basic_intro B (U := U ∩ V) k e (λ y z ↦ (s y (r y z).1,t y (r y z).2))).
    - intros U local x a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (local x a)). intros [V [v [b s]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (v x b)). intros [i [e t]].
      exact (basic_intro B i e (λ y z ↦ s y (t y z))).
  Defined.

  Definition basis_generated : is_basis basis_topology B := λ U ↦ (id _,id _).
End Generate.

Definition basis_covers {X J} {T : Topology X} {B : J → Subset X} (base : is_basis T B) (x : X) :
  exists_merely (λ i ↦ B i x).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((base full).1 (open_full T) x One.pt)).
  intros [i [a _]]. exact (ptr (@Sig.pair _ (λ j ↦ HProp.carrier (B j x)) i a)).
Defined.

Definition basis_refines_meet {X J} {T : Topology X} {B : J → Subset X}
  (base : is_basis T B) (i j : J) (x : X) (a : B i x) (b : B j x) :
  basic_neighborhood B x (B i ∩ B j) :=
  (base _).1 (open_meet T (basis_member_open base i) (basis_member_open base j)) x (a,b).

Definition basis_neighborhood {X J} {T : Topology X} {B : J → Subset X}
  (base : is_basis T B) (x : X) (U : Subset X) :
  neighborhood T x U ↔ basic_neighborhood B x U.
Proof.
  refine '(_, _).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((base V).1 v x a)). intros [i [b t]].
    exact (basic_intro B i b (λ y z ↦ s y (t y z))).
  - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [i [a s]].
    exact (local_intro (basis_member_open base i) a s).
Defined.

(** Finite intersections include the empty intersection. The three constructors
    present exactly the expressions built from generators, the whole set and meet. *)
Inductive FiniteMeet (J : Type) : Type :=
| meet_unit : FiniteMeet J
| meet_generator : J → FiniteMeet J
| meet_pair : FiniteMeet J → FiniteMeet J → FiniteMeet J.
Arguments meet_unit {J}.
Arguments meet_generator {J} _.
Arguments meet_pair {J} _ _.

Fixpoint finite_meet {X J} (S : J → Subset X) (m : FiniteMeet J) : Subset X :=
  match m with
  | meet_unit => full
  | meet_generator j => S j
  | meet_pair a b => finite_meet S a ∩ finite_meet S b
  end.

Definition generated_topology {X J} (S : J → Subset X) : Topology X.
Proof.
  apply (basis_topology (finite_meet S)).
  - intro x. apply ptr. exact (@Sig.pair _ (λ m ↦ HProp.carrier (finite_meet S m x)) meet_unit One.pt).
  - intros i j x a b. exact (basic_intro (finite_meet S) (meet_pair i j) (a,b) (subset_refl _)).
Defined.

Definition subbasis {X J} (T : Topology X) (S : J → Subset X) := is_basis T (finite_meet S).

Definition subbasis_generated {X J} (S : J → Subset X) : subbasis (generated_topology S) S :=
  λ U ↦ (id _,id _).

Definition generator_open {X J} (S : J → Subset X) (j : J) : is_open (generated_topology S) (S j) :=
  member_basic_open (finite_meet S) (meet_generator j).

Definition finite_meet_open {X J} (T : Topology X) (S : J → Subset X)
  (o : ∏ j, is_open T (S j)) (m : FiniteMeet J) : is_open T (finite_meet S m).
Proof.
  elim m using FiniteMeet_rect.
  - exact (open_full T).
  - exact o.
  - intros a ha b hb. exact (open_meet T ha hb).
Defined.

Definition generated_least {X J} (T : Topology X) (S : J → Subset X)
  (o : ∏ j, is_open T (S j)) : coarser (generated_topology S) T.
Proof.
  intros U u. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (u x a)). intros [m [b s]].
  exact (local_intro (finite_meet_open T S o m) b s).
Defined.

Derive Branches FiniteMeet.
