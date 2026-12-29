(** * Characterizations by open and closed operators *)
From HoTTM.Mathematics.Topology Require Export Interior.
Local Open Scope subset_scope.

Definition mem_eq {X} {A B : Subset X} (p : A = B) : A ⊆ B :=
  λ x ↦ transport (λ V ↦ HProp.carrier (V x)) p.

Definition not_full {X} : @complement X full = empty :=
  subset_ext (complement full) empty (λ x n ↦ n One.pt) (λ _ ↦ initial_to _).
Definition not_empty {X} : @complement X empty = full :=
  subset_ext (complement empty) full (λ _ _ ↦ One.pt) (λ _ _ ↦ id _).

Definition not_meet {X} (A B : Subset X) :
  complement (A ∩ B) = complement A ∪ complement B.
Proof.
  apply subset_ext.
  - intros x n. apply (dne ((complement A ∪ complement B) x)). intro no.
    apply n. refine '(_, _).
    + apply (dne (A x)). intro na. exact (no (ptr (Sum.inl na))).
    + apply (dne (B x)). intro nb. exact (no (ptr (Sum.inr nb))).
  - intros x w z. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [na|nb].
    + exact (na z.1).
    + exact (nb z.2).
Defined.

Definition closed_meet {X} (T : Topology X) {A B : Subset X}
  (a : closed T A) (b : closed T B) : closed T (A ∩ B) :=
  transport (λ V ↦ HProp.carrier (is_open T V)) (not_meet A B)⁻¹%_eq (open_join T a b).

Definition open_difference {X} (T : Topology X) {U V : Subset X}
  (u : is_open T U) (v : closed T V) : is_open T (U ∩ complement V) := open_meet T u v.

Definition closed_difference {X} (T : Topology X) {V U : Subset X}
  (v : closed T V) (u : is_open T U) : closed T (V ∩ complement U) :=
  closed_meet T v (closed_complement T u).

Definition closed_intersection {X J} (T : Topology X) (F : J → Subset X)
  (c : ∏ j, closed T (F j)) : closed T (indexed_intersection F).
Proof.
  unfold closed. apply (open_local T). intros x n.
  apply (dne (neighborhood T x (complement (indexed_intersection F)))). intro no.
  apply n. intro j. apply (dne (F j x)). intro m.
  exact (no (local_intro (B := is_open T) (V := complement (F j)) (U := complement (indexed_intersection F)) (c j) m
    (λ y h all ↦ h (all j)))).
Defined.

(** A represented intersection can be tested at points without lowering
    the universe of its indexing family. *)
Definition closed_family_intersections {X} (C : Subset X → HProp) :=
  ∏ (F : Subset X → HProp) (W : Subset X),
    (∏ V, F V → C V) → (∏ x, W x ↔ (∏ V, F V → V x)) → C W.

Definition closed_family_of_topology {X} (T : Topology X) :
  closed_family_intersections (closed T).
Proof.
  intros F W c h. apply (open_local T). intros x n.
  apply (dne (neighborhood T x (complement W))). intro no. apply n. apply ((h x).2).
  intros V v. apply (dne (V x)). intro m.
  exact (no (local_intro (B := is_open T) (V := complement V) (U := complement W)
    (c V v) m (λ y k w ↦ k ((h y).1 w V v)))).
Defined.

Definition topology_of_closed_family {X} (C : Subset X → HProp) (e : C empty)
  (unions : ∏ U V, C U → C V → C (U ∪ V)) (intersections : closed_family_intersections C) : Topology X.
Proof.
  refine 'Topology.literal {| is_open := λ U ↦ C (complement U);
    open_full := transport (λ V ↦ HProp.carrier (C V)) not_full⁻¹%_eq e; open_meet := _; open_local := _ |}.
  - intros U V u v. exact (transport (λ W ↦ HProp.carrier (C W)) (not_meet U V)⁻¹%_eq (unions _ _ u v)).
  - intros U l. apply (intersections (λ V ↦ and (C V) (complement U ⊆ V)) (complement U) (λ _ s ↦ s.1)).
    intro x. refine '(_, _).
    + intros n V v. exact (v.2 x n).
    + intros all a. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (l x a)). intros [G [g [b s]]].
      exact (all (complement G) (g,complement_reverse s) b).
Defined.

Definition closed_family_recovered {X} (C : Subset X → HProp) e unions intersections (V : Subset X) :
  closed (topology_of_closed_family C e unions intersections) V ↔ C V :=
  (transport (λ W ↦ HProp.carrier (C W)) (complement_involution V),
   transport (λ W ↦ HProp.carrier (C W)) (complement_involution V)⁻¹%_eq).

Prod Inductive InteriorOperator (X : Type) :=
  int_op : Subset X → Subset X;
  int_below : ∏ A, int_op A ⊆ A;
  int_idem : ∏ A, int_op (int_op A) = int_op A;
  int_meet : ∏ A B, int_op (A ∩ B) = int_op A ∩ int_op B;
  int_full : int_op full = full.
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

Definition topology_interior_operator {X} {T : Topology X} (I : InteriorOn T) : InteriorOperator X :=
  InteriorOperator.literal {| int_op := small_interior I; int_below := small_interior_below I; int_idem := small_interior_idempotent I;
     int_meet := small_interior_meet I; int_full := small_interior_full I |}.

Definition int_monotone {X} (I : InteriorOperator X) {A B : Subset X}
  (s : A ⊆ B) : int_op I A ⊆ int_op I B.
Proof.
  pose (p := subset_ext A (A ∩ B) (λ x a ↦ (a,s x a)) (λ _ w ↦ w.1)).
  intros x a. exact ((mem_eq (ap (int_op I) p · int_meet I A B)%_eq x a).2).
Defined.

Definition topology_of_interior {X} (I : InteriorOperator X) : Topology X.
Proof.
  refine 'Topology.literal {| is_open := λ U ↦ U ⊆ int_op I U; open_full := mem_eq (int_full I)⁻¹%_eq;
    open_meet := _; open_local := _ |}.
  - intros U V u v x a. exact (mem_eq (int_meet I U V)⁻¹%_eq x (u x a.1,v x a.2)).
  - intros U l x a. refine '(local_rec (int_op I U x) _ (l x a)).
    intros V v b s. exact (int_monotone I s x (v x b)).
Defined.

Definition interiors_of_operator {X} (I : InteriorOperator X) : InteriorOn (topology_of_interior I).
Proof.
  refine 'InteriorOn.literal {| interior := int_op I; interior_spec := _ |}. intros A x. refine '(_, _).
  - intro a. exact (local_intro (B := is_open (topology_of_interior I))
      (V := int_op I A) (mem_eq (int_idem I A)⁻¹%_eq) a (int_below I A)).
  - intro n. refine '(local_rec (int_op I A x) _ n). intros V v a s. exact (int_monotone I s x (v x a)).
Defined.

Definition interior_topology_recovered {X} {T : Topology X} (I : InteriorOn T) (U : Subset X) :
  is_open (topology_of_interior (topology_interior_operator I)) U ↔ is_open T U :=
  (λ h ↦ (small_interior_fixed I U).2 (subset_ext _ _ (small_interior_below I U) h),
   λ o ↦ small_interior_greatest I o (subset_refl U)).

Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive ClosureOperator (X : Type) :=
  cl_op : Subset X → Subset X;
  cl_above : ∏ A, A ⊆ cl_op A;
  cl_idem : ∏ A, cl_op (cl_op A) = cl_op A;
  cl_join : ∏ A B, cl_op (A ∪ B) = cl_op A ∪ cl_op B;
  cl_empty : cl_op empty = empty.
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

Definition topology_closure_operator {X} {T : Topology X} (I : InteriorOn T) : ClosureOperator X :=
  ClosureOperator.literal {| cl_op := negative_closure I; cl_above := negative_closure_above I; cl_idem := negative_closure_idempotent I;
     cl_join := negative_closure_join I; cl_empty := negative_closure_empty I |}.

Definition dual_interior {X} (K : ClosureOperator X) : InteriorOperator X.
Proof.
  refine 'InteriorOperator.literal {| int_op := λ A ↦ complement (cl_op K (complement A));
    int_below := λ A x n ↦ dne (A x) (λ a ↦ n (cl_above K _ x a)); int_idem := _;
    int_meet := _; int_full := _ |}.
  - intro A. exact (ap complement
      (ap (cl_op K) (complement_involution _) · cl_idem K _)%_eq).
  - intros A B. exact (ap complement
      (ap (cl_op K) (not_meet A B) · cl_join K _ _)%_eq · not_join _ _)%_eq.
  - exact (ap complement (ap (cl_op K) not_full · cl_empty K)%_eq · not_empty)%_eq.
Defined.

Definition topology_of_closure {X} (K : ClosureOperator X) :=
  topology_of_interior (dual_interior K).

Definition closure_recovered {X} (K : ClosureOperator X) (A : Subset X) :
  negative_closure (interiors_of_operator (dual_interior K)) A = cl_op K A :=
  (complement_involution _ · ap (cl_op K) (complement_involution A))%_eq.

Definition closure_topology_recovered {X} {T : Topology X} (I : InteriorOn T) (U : Subset X) :
  is_open (topology_of_closure (topology_closure_operator I)) U ↔ is_open T U.
Proof.
  pose (p := (complement_involution _ · ap (small_interior I) (complement_involution U))%_eq :
    int_op (dual_interior (topology_closure_operator I)) U = small_interior I U).
  refine '(_, _).
  - intro h. apply ((interior_topology_recovered I U).1). intros x a. exact (mem_eq p x (h x a)).
  - intros u x a. exact (mem_eq p⁻¹%_eq x ((interior_topology_recovered I U).2 u x a)).
Defined.

(** @math [7.1.60] No neighborhood of a closure point is disjoint from the set. *)
Definition closure_neighborhood {X} (T : Topology X) (A : Subset X) (x : X) :
  closure T A x ↔ (∏ N : Subset X, neighborhood T x N → ((N ∩ A) ⊆ empty) → 0).
Proof.
  refine '(_, _).
  - intros c N n dis. apply ((closure_negative T A x).1 c).
    exact (neighborhood_upward (U := N) (V := complement A) (λ y z a ↦ dis y (z,a)) n).
  - intro h. apply ((closure_negative T A x).2). intro i.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ i). intros [V [v [b s]]].
    exact (h V (open_neighborhood T v b) (λ y w ↦ s y w.1 w.2)).
Defined.

Definition open_meets_closure {X} (T : Topology X) {U A : Subset X} (u : is_open T U) :
  (((U ∩ closure T A) ⊆ empty) → 0) → (((U ∩ A) ⊆ empty) → 0) :=
  λ h dis ↦ h (λ x w ↦ (closure_neighborhood T A x).1 w.2 U (open_neighborhood T u w.1) dis).

Definition boundary_closed {X} (T : Topology X) (A : Subset X) :
  closure T (boundary T A) = boundary T A.
Proof.
  apply subset_ext.
  - intros x h. refine '(_, _).
    + intros V v s. exact (h V v (λ y b ↦ b.1 V v s)).
    + intros V v s. exact (h V v (λ y b ↦ b.2 V v s)).
  - exact (closure_above T _).
Defined.

Definition closure_union_boundary {X} (T : Topology X) (A : Subset X) :
  closure T A = A ∪ boundary T A.
Proof.
  apply subset_ext.
  - intros x c. elim (lem (A x)) using Sum.Sum_rect.
    + intro a. exact (ptr (Sum.inl a)).
    + intro n. exact (ptr (Sum.inr (c,closure_above T (complement A) x n))).
  - intros x w. refine '(PropTrunc_rec (HProp.witness (closure T A x)) _ w).
    intros [a|b]. exact (closure_above T A x a). exact b.1.
Defined.

Definition interior_excludes_boundary {X} (T : Topology X) (A : Subset X) :
  (interior T A ∩ boundary T A) ⊆ empty :=
  λ x w ↦ (closure_negative T _ x).1 w.2.2
    (interior_monotone T (A := A) (B := complement (complement A)) (λ _ ↦ double_negation_intro) x w.1).

Definition interior_diff_boundary {X} (T : Topology X) (A : Subset X) :
  interior T A = A ∩ complement (boundary T A).
Proof.
  apply subset_ext.
  - intros x a. exact (interior_below T A x a,λ b ↦ interior_excludes_boundary T A x (a,b)).
  - intros x w. exact (interior_monotone T (mem_eq (complement_involution A)) x
      (exterior_of_not_closure (T := T) (A := complement A) (x := x)
        (λ c ↦ w.2 (closure_above T A x w.1,c)))).
Defined.

Definition boundary_trichotomy {X} (T : Topology X) (A : Subset X) (x : X) :
  interior T A x + (boundary T A x + interior T (complement A) x).
Proof.
  elim (lem (interior T A x)) using Sum.Sum_rect.
  - intro a. exact (Sum.inl a).
  - intro n. apply Sum.inr. elim (lem (interior T (complement A) x)) using Sum.Sum_rect.
    + intro c. exact (Sum.inr c).
    + intro k. apply Sum.inl. refine '((closure_negative T _ x).2 k, _).
      apply ((closure_negative T _ x).2). intro b.
      exact (n (interior_monotone T (mem_eq (complement_involution A)) x b)).
Defined.

Definition boundary_pieces_disjoint {X} (T : Topology X) (A : Subset X) :
  ((interior T A ∩ boundary T A) ⊆ empty) ×
  (((interior T A ∩ interior T (complement A)) ⊆ empty) ×
   ((boundary T A ∩ interior T (complement A)) ⊆ empty)) :=
  (interior_excludes_boundary T A,
   (λ x w ↦ interior_below T (complement A) x w.2 (interior_below T A x w.1),
    λ x w ↦ (closure_negative T A x).1 w.1.1 w.2)).
