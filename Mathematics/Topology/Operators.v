(** * Characterizations by open and closed operators *)
From HoTTM.Mathematics.Topology Require Export Interior.
Local Open Scope subset_scope.

Definition mem_path {X} {A B : Subset X} (p : A = B) : A ⊆ B :=
  λ x ↦ transport (λ V ↦ hProp.type (V x)) p.

Definition not_full {X} : @complement X full = empty :=
  subset_ext (complement full) empty (λ x n ↦ n One.pt) (λ _ ↦ initial_to _).
Definition not_empty {X} : @complement X empty = full :=
  subset_ext (complement empty) full (λ _ _ ↦ One.pt) (λ _ _ ↦ id _).

Definition not_meet {X} (d : DNE) (A B : Subset X) :
  complement (A ∩ B) = complement A ∪ complement B.
Proof.
  apply subset_ext.
  - intros x n. apply (d ((complement A ∪ complement B) x)). intro no.
    apply n. refine '(_, _).
    + apply (d (A x)). intro na. exact (no (ptr (Sum.inl na))).
    + apply (d (B x)). intro nb. exact (no (ptr (Sum.inr nb))).
  - intros x w z. refine '(PropTrunc_rec (hProp.witness hPropZero) _ w). intros [na|nb].
    + exact (na z.1).
    + exact (nb z.2).
Defined.

Definition closed_meet {X} (d : DNE) (T : Topology X) {A B : Subset X}
  (a : closed T A) (b : closed T B) : closed T (A ∩ B) :=
  transport (λ V ↦ hProp.type (is_open T V)) (not_meet d A B)⁻¹%_eq (open_join T a b).

Definition open_difference {X} (T : Topology X) {U V : Subset X}
  (u : is_open T U) (v : closed T V) : is_open T (U ∩ complement V) := open_meet T u v.

Definition closed_difference {X} (d : DNE) (T : Topology X) {V U : Subset X}
  (v : closed T V) (u : is_open T U) : closed T (V ∩ complement U) :=
  closed_meet d T v (closed_complement d T u).

Definition closed_intersection {X J} (d : DNE) (T : Topology X) (F : J → Subset X)
  (c : ∏ j, closed T (F j)) : closed T (indexed_intersection F).
Proof.
  unfold closed. apply (open_local T). intros x n.
  apply (d (neighborhood T x (complement (indexed_intersection F)))). intro no.
  apply n. intro j. apply (dne_at d (F j x)). intro m.
  exact (no (local_intro (B := is_open T) (V := complement (F j)) (U := complement (indexed_intersection F)) (c j) m
    (λ y h all ↦ h (all j)))).
Defined.

(** A represented intersection can be tested at points without lowering
    the universe of its indexing family. *)
Definition closed_family_intersections {X} (C : Subset X → hProp) :=
  ∏ (F : Subset X → hProp) (W : Subset X),
    (∏ V, F V → C V) → (∏ x, W x ↔ (∏ V, F V → V x)) → C W.

Definition closed_family_of_topology {X} (d : DNE) (T : Topology X) :
  closed_family_intersections (closed T).
Proof.
  intros F W c h. apply (open_local T). intros x n.
  apply (dne_at d (neighborhood T x (complement W))). intro no. apply n. apply ((h x).2).
  intros V v. apply (dne_at d (V x)). intro m.
  exact (no (local_intro (B := is_open T) (V := complement V) (U := complement W)
    (c V v) m (λ y k w ↦ k ((h y).1 w V v)))).
Defined.

Definition topology_of_closed_family {X} (d : DNE) (C : Subset X → hProp) (e : C empty)
  (unions : ∏ U V, C U → C V → C (U ∪ V)) (intersections : closed_family_intersections C) : Topology X.
Proof.
  refine '{| is_open := λ U ↦ C (complement U);
    open_full := transport (λ V ↦ hProp.type (C V)) not_full⁻¹%_eq e; open_meet := _; open_local := _ |}.
  - intros U V u v. exact (transport (λ W ↦ hProp.type (C W)) (not_meet d U V)⁻¹%_eq (unions _ _ u v)).
  - intros U l. apply (intersections (λ V ↦ and (C V) (complement U ⊆ V)) (complement U) (λ _ s ↦ s.1)).
    intro x. refine '(_, _).
    + intros n V v. exact (v.2 x n).
    + intros all a. refine '(PropTrunc_rec (hProp.witness hPropZero) _ (l x a)). intros [G [g [b s]]].
      exact (all (complement G) (g,complement_reverse s) b).
Defined.

Definition closed_family_recovered {X} (d : DNE) (C : Subset X → hProp) e unions intersections (V : Subset X) :
  closed (topology_of_closed_family d C e unions intersections) V ↔ C V :=
  (transport (λ W ↦ hProp.type (C W)) (complement_involution d V),
   transport (λ W ↦ hProp.type (C W)) (complement_involution d V)⁻¹%_eq).

Prod Inductive InteriorOperator (X : Type) := {
  int_op : Subset X → Subset X;
  int_below : ∏ A, int_op A ⊆ A;
  int_idem : ∏ A, int_op (int_op A) = int_op A;
  int_meet : ∏ A B, int_op (A ∩ B) = int_op A ∩ int_op B;
  int_full : int_op full = full
}.
Export InteriorOperator (InteriorOperator(..), int_op_pred, int_below_pred, int_idem_pred, int_meet_pred).
Notation int_op := InteriorOperator.int_op (only parsing).
Notation int_below := InteriorOperator.int_below (only parsing).
Notation int_idem := InteriorOperator.int_idem (only parsing).
Notation int_meet := InteriorOperator.int_meet (only parsing).
Notation int_full := InteriorOperator.int_full (only parsing).
Arguments int_op {X} _ _.
Arguments int_below {X} _ _.
Arguments int_idem {X} _ _.
Arguments int_meet {X} _ _ _.
Arguments int_full {X} _.

Definition topology_interior_operator {X} {T : Topology X} (I : Interiors T) : InteriorOperator X :=
  {| int_op := interior I; int_below := interior_below I; int_idem := interior_idempotent I;
     int_meet := interior_meet I; int_full := interior_full I |}.

Definition int_monotone {X} (I : InteriorOperator X) {A B : Subset X}
  (s : A ⊆ B) : int_op I A ⊆ int_op I B.
Proof.
  pose (p := subset_ext A (A ∩ B) (λ x a ↦ (a,s x a)) (λ _ w ↦ w.1)).
  intros x a. exact ((mem_path (ap (int_op I) p · int_meet I A B)%_eq x a).2).
Defined.

Definition topology_of_interior {X} (I : InteriorOperator X) : Topology X.
Proof.
  refine '{| is_open := λ U ↦ U ⊆ int_op I U; open_full := mem_path (int_full I)⁻¹%_eq;
    open_meet := _; open_local := _ |}.
  - intros U V u v x a. exact (mem_path (int_meet I U V)⁻¹%_eq x (u x a.1,v x a.2)).
  - intros U l x a. refine '(local_rec (int_op I U x) _ (l x a)).
    intros V v b s. exact (int_monotone I s x (v x b)).
Defined.

Definition interiors_of_operator {X} (I : InteriorOperator X) : Interiors (topology_of_interior I).
Proof.
  refine '{| interior := int_op I; interior_spec := _ |}. intros A x. refine '(_, _).
  - intro a. exact (local_intro (B := is_open (topology_of_interior I))
      (V := int_op I A) (mem_path (int_idem I A)⁻¹%_eq) a (int_below I A)).
  - intro n. refine '(local_rec (int_op I A x) _ n). intros V v a s. exact (int_monotone I s x (v x a)).
Defined.

Definition interior_topology_recovered {X} {T : Topology X} (I : Interiors T) (U : Subset X) :
  is_open (topology_of_interior (topology_interior_operator I)) U ↔ is_open T U :=
  (λ h ↦ (interior_fixed I U).2 (subset_ext _ _ (interior_below I U) h),
   λ o ↦ interior_greatest I o (subset_refl U)).

Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive ClosureOperator (X : Type) := {
  cl_op : Subset X → Subset X;
  cl_above : ∏ A, A ⊆ cl_op A;
  cl_idem : ∏ A, cl_op (cl_op A) = cl_op A;
  cl_join : ∏ A B, cl_op (A ∪ B) = cl_op A ∪ cl_op B;
  cl_empty : cl_op empty = empty
}.
Local Set Polymorphic Inductive Cumulativity.
Export ClosureOperator (ClosureOperator(..), cl_op_pred, cl_above_pred, cl_idem_pred, cl_join_pred).
Notation cl_op := ClosureOperator.cl_op (only parsing).
Notation cl_above := ClosureOperator.cl_above (only parsing).
Notation cl_idem := ClosureOperator.cl_idem (only parsing).
Notation cl_join := ClosureOperator.cl_join (only parsing).
Notation cl_empty := ClosureOperator.cl_empty (only parsing).
Arguments cl_op {X} _ _.
Arguments cl_above {X} _ _.
Arguments cl_idem {X} _ _.
Arguments cl_join {X} _ _ _.
Arguments cl_empty {X} _.

Definition topology_closure_operator {X} (d : DNE) {T : Topology X} (I : Interiors T) : ClosureOperator X :=
  {| cl_op := closure I; cl_above := closure_above I; cl_idem := closure_idempotent I;
     cl_join := closure_join d I; cl_empty := closure_empty I |}.

Definition dual_interior {X} (d : DNE) (K : ClosureOperator X) : InteriorOperator X.
Proof.
  refine '{| int_op := λ A ↦ complement (cl_op K (complement A));
    int_below := λ A x n ↦ d (A x) (λ a ↦ n (cl_above K _ x a)); int_idem := _;
    int_meet := _; int_full := _ |}.
  - intro A. exact (ap complement
      (ap (cl_op K) (complement_involution d _) · cl_idem K _)%_eq).
  - intros A B. exact (ap complement
      (ap (cl_op K) (not_meet d A B) · cl_join K _ _)%_eq · not_join _ _)%_eq.
  - exact (ap complement (ap (cl_op K) not_full · cl_empty K)%_eq · not_empty)%_eq.
Defined.

Definition topology_of_closure {X} (d : DNE) (K : ClosureOperator X) :=
  topology_of_interior (dual_interior d K).

Definition closure_recovered {X} (d : DNE) (K : ClosureOperator X) (A : Subset X) :
  closure (interiors_of_operator (dual_interior d K)) A = cl_op K A :=
  (complement_involution d _ · ap (cl_op K) (complement_involution d A))%_eq.

Definition closure_topology_recovered {X} (d : DNE) {T : Topology X} (I : Interiors T) (U : Subset X) :
  is_open (topology_of_closure d (topology_closure_operator d I)) U ↔ is_open T U.
Proof.
  pose (p := (complement_involution d _ · ap (interior I) (complement_involution d U))%_eq :
    int_op (dual_interior d (topology_closure_operator d I)) U = interior I U).
  refine '(_, _).
  - intro h. apply ((interior_topology_recovered I U).1). intros x a. exact (mem_path p x (h x a)).
  - intros u x a. exact (mem_path p⁻¹%_eq x ((interior_topology_recovered I U).2 u x a)).
Defined.

Definition closure_neighborhood {X} {T : Topology X} (I : Interiors T) (A : Subset X) (x : X) :
  closure I A x ↔ (∏ N : Subset X, neighborhood T x N → ((N ∩ A) ⊆ empty) → 0).
Proof.
  refine '(_, _).
  - intros c N n dis. apply c. apply ((interior_spec I _ x).2).
    exact (neighborhood_upward (U := N) (V := complement A) (λ y z a ↦ dis y (z,a)) n).
  - intros h i. exact (h (complement A) ((interior_spec I _ x).1 i) (λ _ w ↦ w.1 w.2)).
Defined.

Definition open_meets_closure {X} {T : Topology X} (I : Interiors T) {U A : Subset X} (u : is_open T U) :
  (((U ∩ closure I A) ⊆ empty) → 0) → (((U ∩ A) ⊆ empty) → 0) :=
  λ h dis ↦ h (λ x w ↦ (closure_neighborhood I A x).1 w.2 U (open_neighborhood T u w.1) dis).

Definition boundary_closed {X} (d : DNE) {T : Topology X} (I : Interiors T) (A : Subset X) :
  closed T (boundary I A).
Proof.
  unfold closed. exact (transport (λ V ↦ hProp.type (is_open T V)) (not_meet d _ _)⁻¹%_eq
    (open_join T (closure_closed d I A) (closure_closed d I (complement A)))).
Defined.

Definition closure_union_boundary {X} (d : DNE) {T : Topology X} (I : Interiors T) (A : Subset X) :
  closure I A = A ∪ boundary I A.
Proof.
  apply subset_ext.
  - intros x c. apply (d ((A ∪ boundary I A) x)). intro no.
    apply no. apply ptr. apply Sum.inr. refine '(c, _).
    intro n. exact (no (ptr (Sum.inl (d (A x) (interior_below I _ x n))))).
  - intros x w. refine '(PropTrunc_rec (hProp.witness (closure I A x)) _ w).
    intros [a|b]. exact (closure_above I A x a). exact b.1.
Defined.

Definition interior_diff_boundary {X} (d : DNE) {T : Topology X} (I : Interiors T) (A : Subset X) :
  interior I A = A ∩ complement (boundary I A).
Proof.
  apply subset_ext.
  - intros x a. refine '(interior_below I A x a, _). intro b. apply b.2.
    exact (interior_monotone I (A := A) (B := complement (complement A)) (λ _ ↦ DNeg) x a).
  - intros x w. apply (d (interior I A x)). intro n. apply w.2.
    refine '(closure_above I A x w.1, _). intro b.
    exact (n (interior_monotone I (mem_path (complement_involution d A)) x b)).
Defined.

Definition boundary_trichotomy {X} (l : LEM) {T : Topology X} (I : Interiors T) (A : Subset X) (x : X) :
  interior I A x + (boundary I A x + interior I (complement A) x).
Proof.
  elim (l (interior I A x)) using Sum.Sum_rect.
  - intro a. exact (Sum.inl a).
  - intro n. apply Sum.inr. elim (decide_at l (interior I (complement A) x)) using Sum.Sum_rect.
    + intro c. exact (Sum.inr c).
    + intro k. apply Sum.inl. refine '(k, _). intro b. apply n.
      refine '(interior_monotone I (A := complement (complement A)) (B := A) _ x b).
      intros y m. elim (decide_at l (A y)) using Sum.Sum_rect.
      * exact (id _).
      * intro na. exact (initial_to _ (m na)).
Defined.

Definition boundary_pieces_disjoint {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  ((interior I A ∩ boundary I A) ⊆ empty) ×
  (((interior I A ∩ interior I (complement A)) ⊆ empty) ×
   ((boundary I A ∩ interior I (complement A)) ⊆ empty)).
Proof.
  refine '(_, _).
  - intros x w. apply w.2.2. exact (interior_monotone I (A := A) (B := complement (complement A))
      (λ _ ↦ DNeg) x w.1).
  - refine '(_, _).
    + intros x w. exact (interior_below I _ x w.2 (interior_below I A x w.1)).
    + intros x w. exact (w.1.1 w.2).
Defined.

