(** * Interior, closure, and boundary *)
From HoTTM.Mathematics.Topology Require Export Spaces.
From HoTTM.Mathematics Require Import SmallTypes.
Local Open Scope subset_scope.

(** The interior is the union of the small open subsets of A. Only the
    witnesses for openness have a fixed membership universe. *)
(** @math [7.1.20] All open parts of a set together. The predicate can live one universe higher. *)
Definition interior {X} (T : Topology X) (A : Subset X) : Subset X :=
  λ x ↦ neighborhood T x A.

Definition interior_below {X} (T : Topology X) (A : Subset X) :
  interior T A ⊆ A := λ _ ↦ neighborhood_point.

(** @math [7.1.30] Every open part lies inside the interior. *)
Definition interior_greatest {X} (T : Topology X) {U A : Subset X}
  (u : is_open T U) (s : U ⊆ A) : U ⊆ interior T A :=
  λ _ a ↦ local_intro u a s.

Definition interior_monotone {X} (T : Topology X) {A B : Subset X}
  (s : A ⊆ B) : interior T A ⊆ interior T B :=
  λ _ ↦ neighborhood_upward s.

Definition interior_fixed {X} (T : Topology X) (U : Subset X) :
  is_open T U ↔ (U ⊆ interior T U) := open_iff_neighborhood T U.

(** @math [7.1.40] Taking the interior again adds nothing. *)
Definition interior_idempotent {X} (T : Topology X) (A : Subset X) :
  interior T (interior T A) = interior T A.
Proof.
  apply subset_ext.
  - exact (interior_below T _).
  - intro x. exact (local_rec (interior T (interior T A) x)
      (λ V v a s ↦ local_intro v a (interior_greatest T v s))).
Defined.

Definition interior_full {X} (T : Topology X) : interior T full = full :=
  subset_ext (interior T full) full (λ _ _ ↦ One.pt) (λ x _ ↦ local_intro (U := full) (open_full T) One.pt (λ _ _ ↦ One.pt)).

Definition interior_meet {X} (T : Topology X) (A B : Subset X) :
  interior T (A ∩ B) = interior T A ∩ interior T B :=
  subset_ext (interior T (A ∩ B)) (interior T A ∩ interior T B) (λ x n ↦
    (interior_monotone T (A := A ∩ B) (B := A) (λ _ w ↦ w.1) x n,
     interior_monotone T (A := A ∩ B) (B := B) (λ _ w ↦ w.2) x n))
    (λ x w ↦ neighborhood_meet T w.1 w.2).

(** Representatives in the original powerset. A general existential over
    all small open subsets lives one universe higher. The following
    interface needs small representatives only for these particular predicates. *)
(* The predicates range over a fixed powerset. Inferring cumulative variance
   for this bundle unfolds the truncation construction inside neighborhood. *)
Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive InteriorOn {X : Type} (T : Topology X) :=
  interior : Subset X → Subset X;
  interior_spec : ∏ (A : Subset X) x, interior A x ↔ neighborhood T x A.
Local Set Polymorphic Inductive Cumulativity.
Export InteriorOn (InteriorOn(..), interior_pred).
Notation small_interior := InteriorOn.interior (only parsing).
Notation interior_spec := InteriorOn.interior_spec (only parsing).
Arguments small_interior {X T} _ _.
Arguments interior_spec {X T} _ _ _.

Definition interior_open {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  is_open T (small_interior I A).
Proof.
  apply (open_local T). intros x a.
  refine '(local_rec _ _ ((interior_spec I A x).1 a)). intros V v b s.
  exact (local_intro v b (λ y c ↦ (interior_spec I A y).2 (local_intro v c s))).
Defined.

Definition small_interior_below {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  small_interior I A ⊆ A := λ x a ↦ neighborhood_point ((interior_spec I A x).1 a).

Definition small_interior_greatest {X} {T : Topology X} (I : InteriorOn T) {U A : Subset X}
  (o : is_open T U) (s : U ⊆ A) : U ⊆ small_interior I A :=
  λ x u ↦ (interior_spec I A x).2 (local_intro o u s).

Definition small_interior_monotone {X} {T : Topology X} (I : InteriorOn T) {A B : Subset X}
  (s : A ⊆ B) : small_interior I A ⊆ small_interior I B :=
  small_interior_greatest I (interior_open I A) (λ x a ↦ s x (small_interior_below I A x a)).

Definition small_interior_fixed {X} {T : Topology X} (I : InteriorOn T) (U : Subset X) :
  is_open T U ↔ (small_interior I U = U).
Proof.
  refine '((λ o ↦ subset_ext _ _ (small_interior_below I U) (small_interior_greatest I o (subset_refl U))), _).
  intro p. exact (transport (λ V ↦ HProp.carrier (is_open T V)) p (interior_open I U)).
Defined.

Definition small_interior_idempotent {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  small_interior I (small_interior I A) = small_interior I A := (small_interior_fixed I _).1 (interior_open I A).

Definition small_interior_full {X} {T : Topology X} (I : InteriorOn T) :
  small_interior I full = full := (small_interior_fixed I _).1 (open_full T).

Definition small_interior_meet {X} {T : Topology X} (I : InteriorOn T) (A B : Subset X) :
  small_interior I (A ∩ B) = small_interior I A ∩ small_interior I B.
Proof.
  apply subset_ext.
  - intros x a. exact (small_interior_monotone I (A := A ∩ B) (B := A) (λ _ z ↦ z.1) x a,
      small_interior_monotone I (A := A ∩ B) (B := B) (λ _ z ↦ z.2) x a).
  - apply (small_interior_greatest I (open_meet T (interior_open I A) (interior_open I B))).
    intros x w. exact (small_interior_below I A x w.1, small_interior_below I B x w.2).
Defined.

Definition discrete_interiors (X : Type) : InteriorOn (discrete X) :=
  InteriorOn.literal {| interior := id (Subset X); interior_spec := λ A x ↦
       (λ a ↦ open_neighborhood (discrete X) (U := A) One.pt a, neighborhood_point) |}.

Definition interiors_from_small_neighborhoods {X : Type} (T : Topology X)
  (small : ∏ (A : Subset X) x, Small (neighborhood T x A)) : InteriorOn T.
Proof.
  refine 'InteriorOn.literal {| interior := λ A x ↦ HProp.literal {| carrier := Small.carrier (small A x); witness := _ |}; interior_spec := _ |}.
  - intros a b. apply (equiv_injective (Small.equiv (small A x))). apply (HProp.witness (neighborhood T x A)).
  - intros A x. exact (Equiv.map (Small.equiv (small A x)),Equiv.inverse (Small.equiv (small A x))).
Defined.

Definition interiors_from_decisions {X} (T : Topology X)
  (dec : ∏ (A : Subset X) x, decidability_prop (neighborhood T x A)) : InteriorOn T :=
  InteriorOn.literal {| interior := λ A x ↦ decided_truth _ (dec A x);
     interior_spec := λ A x ↦ decided_truth_spec _ (dec A x) |}.

Definition classical_interiors {X} (T : Topology X) : InteriorOn T :=
  interiors_from_decisions T (λ A x ↦ lem (neighborhood T x A)).

Definition closed_join {X} (T : Topology X) {A B : Subset X}
  (a : closed T A) (b : closed T B) : closed T (A ∪ B).
Proof.
  exact (transport (λ U ↦ HProp.carrier (is_open T U)) (not_join A B)⁻¹%_eq (open_meet T a b)).
Defined.

Definition closed_complement {X} (T : Topology X) {U : Subset X}
  (u : is_open T U) : closed T (complement U).
Proof. exact (transport (λ V ↦ HProp.carrier (is_open T V)) (complement_involution U)⁻¹%_eq u). Defined.

(** Intersection of all small closed supersets, in the universe of that quantification. *)
Definition in_closure {X} (T : Topology X) (A : Subset X) (x : X) : HProp :=
  forall_hprop (λ V : Subset X ↦ forall_hprop (λ _ : closed T V ↦ forall_hprop (λ _ : A ⊆ V ↦ V x))).

(** The negative formula gives an endomorphism of the original powerset.
    Its agreement with the intersection definition is proved in closure_as_intersection. *)
Definition negative_closure {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) : Subset X :=
  complement (small_interior I (complement A)).

Definition negative_closure_above {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  A ⊆ negative_closure I A := λ x a n ↦ small_interior_below I _ x n a.

Definition negative_closure_monotone {X} {T : Topology X} (I : InteriorOn T) {A B : Subset X}
  (s : A ⊆ B) : negative_closure I A ⊆ negative_closure I B :=
  complement_reverse (small_interior_monotone I (complement_reverse s)).

Definition negative_closure_closed {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  closed T (negative_closure I A) := closed_complement T (interior_open I _).

Definition negative_closure_least {X} {T : Topology X} (I : InteriorOn T) {A V : Subset X}
  (v : closed T V) (s : A ⊆ V) : negative_closure I A ⊆ V :=
  λ x c ↦ dne (V x) (λ n ↦ c (small_interior_greatest I v (complement_reverse s) x n)).

Definition closure_as_intersection {X} {T : Topology X} (I : InteriorOn T)
  (A : Subset X) (x : X) :
  negative_closure I A x ↔ in_closure T A x.
Proof.
  refine '(_, _).
  - intros c V v s. exact (negative_closure_least I v s x c).
  - intro h. exact (h (negative_closure I A) (negative_closure_closed I A) (negative_closure_above I A)).
Defined.

Definition negative_closure_fixed {X} {T : Topology X} (I : InteriorOn T) (V : Subset X) :
  closed T V ↔ (negative_closure I V = V).
Proof.
  refine '((λ v ↦ subset_ext _ _ (negative_closure_least I v (subset_refl V)) (negative_closure_above I V)), _).
  intro p. exact (transport (λ A ↦ HProp.carrier (closed T A)) p (negative_closure_closed I V)).
Defined.

Definition negative_closure_idempotent {X} {T : Topology X} (I : InteriorOn T) (A : Subset X) :
  negative_closure I (negative_closure I A) = negative_closure I A.
Proof.
  apply subset_ext.
  - intros x c n. apply c. exact (small_interior_greatest I (A := complement (negative_closure I A))
      (interior_open I (complement A)) (λ _ b k ↦ k b) x n).
  - exact (negative_closure_above I (negative_closure I A)).
Defined.

Definition negative_closure_join {X} {T : Topology X} (I : InteriorOn T) (A B : Subset X) :
  negative_closure I (A ∪ B) = negative_closure I A ∪ negative_closure I B.
Proof.
  apply subset_ext.
  - apply (negative_closure_least I (closed_join T (negative_closure_closed I A) (negative_closure_closed I B))).
    intros x w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|b].
    + exact (ptr (Sum.inl (negative_closure_above I A x a))).
    + exact (ptr (Sum.inr (negative_closure_above I B x b))).
  - intros x w. refine '(PropTrunc_rec (HProp.witness (negative_closure I (A ∪ B) x)) _ w). intros [a|b].
    + exact (negative_closure_monotone I (A := A) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inl t)) x a).
    + exact (negative_closure_monotone I (A := B) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inr t)) x b).
Defined.

Definition closed_empty {X} (T : Topology X) : closed T empty :=
  open_local T _ (λ x _ ↦ local_intro (U := complement empty) (open_full T)
    One.pt (λ _ _ ↦ id _)).

Definition closed_full {X} (T : Topology X) : closed T full :=
  open_local T (complement full) (λ x n ↦ initial_to _ (n One.pt)).

Definition negative_closure_empty {X} {T : Topology X} (I : InteriorOn T) : negative_closure I empty = empty :=
  subset_ext (negative_closure I empty) empty (λ x c ↦ c (small_interior_greatest I (closed_empty T) (subset_refl _) x (id _)))
    (negative_closure_above I empty).

(** @math [7.1.50] Intersect all closed supersets. *)
Definition closure {X} (T : Topology X) (A : Subset X) : Subset X := in_closure T A.

Definition closure_above {X} (T : Topology X) (A : Subset X) :
  A ⊆ closure T A := λ x a V _ s ↦ s x a.

Definition closure_least {X} (T : Topology X) {A V : Subset X}
  (v : closed T V) (s : A ⊆ V) : closure T A ⊆ V := λ _ c ↦ c V v s.

Definition closure_monotone {X} (T : Topology X) {A B : Subset X}
  (s : A ⊆ B) : closure T A ⊆ closure T B :=
  λ x c V v t ↦ c V v (λ y a ↦ t y (s y a)).

Definition closure_idempotent {X} (T : Topology X) (A : Subset X) :
  closure T (closure T A) = closure T A :=
  subset_ext (closure T (closure T A)) (closure T A) (λ x c V v s ↦ c V v (closure_least T v s)) (closure_above T _).

Definition closure_empty {X} (T : Topology X) : closure T empty = empty :=
  subset_ext (closure T empty) empty (λ x h ↦ h empty (closed_empty T) (λ _ ↦ id _)) (λ _ ↦ initial_to _).

Definition closure_of_closed {X} {T : Topology X} {V : Subset X} (v : closed T V) :
  closure T V ⊆ V := closure_least T v (subset_refl _).

(** Passing from closed tests to disjoint open tests uses complementation.
    The intersection laws above require neither complementation nor resizing. *)
Definition closure_negative {X} (T : Topology X) (A : Subset X) (x : X) :
  closure T A x ↔ (interior T (complement A) x → 0).
Proof.
  refine '(_, _).
  - intros c n. refine '(PropTrunc_rec (HProp.witness empty_prop) _ n).
    intros [U [u [a s]]]. exact (c (complement U) (closed_complement T u)
      (λ y b t ↦ s y t b) a).
  - intros n V v s. apply (dne (V x)). intro k.
    exact (n (local_intro (B := is_open T) (V := complement V) v k (complement_reverse s))).
Defined.

Definition exterior_of_not_closure {X} {T : Topology X} {A : Subset X} {x : X}
  (n : closure T A x → 0) : interior T (complement A) x :=
  dne (interior T (complement A) x) (λ k ↦ n ((closure_negative T A x).2 k)).

Definition closure_fixed {X} (T : Topology X) (V : Subset X) :
  closed T V ↔ (closure T V ⊆ V) :=
  (λ v : closed T V ↦ closure_of_closed (V := V) v,λ s : closure T V ⊆ V ↦ open_local T (complement V) (λ x n ↦
    exterior_of_not_closure (T := T) (A := V) (x := x) (λ c ↦ n (s x c)))).

Definition closure_join {X} (T : Topology X) (A B : Subset X) :
  closure T (A ∪ B) = closure T A ∪ closure T B.
Proof.
  apply subset_ext.
  - intros x c. apply (dne ((closure T A ∪ closure T B) x)). intro n.
    apply ((closure_negative T _ x).1 c).
    pose (a := exterior_of_not_closure (T := T) (A := A) (x := x) (λ h ↦ n (ptr (Sum.inl h)))).
    pose (b := exterior_of_not_closure (T := T) (A := B) (x := x) (λ h ↦ n (ptr (Sum.inr h)))).
    refine '(neighborhood_upward (U := complement A ∩ complement B) _ (neighborhood_meet T a b)).
    intros y w k. refine '(PropTrunc_rec (HProp.witness empty_prop) _ k).
    intros [p|q]. exact (w.1 p). exact (w.2 q).
  - intros x w. refine '(PropTrunc_rec (HProp.witness (closure T (A ∪ B) x)) _ w). intros [a|b].
    + exact (closure_monotone T (A := A) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inl t)) x a).
    + exact (closure_monotone T (A := B) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inr t)) x b).
Defined.

Definition boundary {X} (T : Topology X) (A : Subset X) : Subset X :=
  closure T A ∩ closure T (complement A).
