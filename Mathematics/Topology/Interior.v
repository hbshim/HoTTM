(** * Interior, closure, and boundary *)
From HoTTM.Mathematics.Topology Require Export Spaces.
From HoTTM.Mathematics Require Import SmallTypes.
Local Open Scope subset_scope.

(** The interior is the largest open subset. A general existential over
    all small open subsets lives one universe higher. The following
    interface needs small representatives only for these particular predicates. *)
(* The predicates range over a fixed powerset. Inferring cumulative variance
   for this bundle unfolds the truncation construction inside neighborhood. *)
Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive Interiors@{x p o +} {X : Type@{x}} (T : Topology@{x o p _ _ _ _ _ _ _} X) := {
  interior : Subset@{x p} X → Subset@{x p} X;
  interior_spec : ∏ (A : Subset X) x, interior A x ↔ neighborhood T x A
}.
Local Set Polymorphic Inductive Cumulativity.
Export Interiors (Interiors(..), interior_pred).
Notation interior := Interiors.interior (only parsing).
Notation interior_spec := Interiors.interior_spec (only parsing).
Arguments interior {X T} _ _.
Arguments interior_spec {X T} _ _ _.

Definition interior_open {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  is_open T (interior I A).
Proof.
  apply (open_local T). intros x a.
  refine '(local_rec _ _ ((interior_spec I A x).1 a)). intros V v b s.
  exact (local_intro v b (λ y c ↦ (interior_spec I A y).2 (local_intro v c s))).
Defined.

Definition interior_below {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  interior I A ⊆ A := λ x a ↦ neighborhood_point ((interior_spec I A x).1 a).

Definition interior_greatest {X} {T : Topology X} (I : Interiors T) {U A : Subset X}
  (o : is_open T U) (s : U ⊆ A) : U ⊆ interior I A :=
  λ x u ↦ (interior_spec I A x).2 (local_intro o u s).

Definition interior_monotone {X} {T : Topology X} (I : Interiors T) {A B : Subset X}
  (s : A ⊆ B) : interior I A ⊆ interior I B :=
  interior_greatest I (interior_open I A) (λ x a ↦ s x (interior_below I A x a)).

Definition interior_fixed {X} {T : Topology X} (I : Interiors T) (U : Subset X) :
  is_open T U ↔ (interior I U = U).
Proof.
  refine '((λ o ↦ subset_ext _ _ (interior_below I U) (interior_greatest I o (subset_refl U))), _).
  intro p. exact (transport (λ V ↦ hProp.type (is_open T V)) p (interior_open I U)).
Defined.

Definition interior_idempotent {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  interior I (interior I A) = interior I A := (interior_fixed I _).1 (interior_open I A).

Definition interior_full {X} {T : Topology X} (I : Interiors T) :
  interior I full = full := (interior_fixed I _).1 (open_full T).

Definition interior_meet {X} {T : Topology X} (I : Interiors T) (A B : Subset X) :
  interior I (A ∩ B) = interior I A ∩ interior I B.
Proof.
  apply subset_ext.
  - intros x a. exact (interior_monotone I (A := A ∩ B) (B := A) (λ _ z ↦ z.1) x a,
      interior_monotone I (A := A ∩ B) (B := B) (λ _ z ↦ z.2) x a).
  - apply (interior_greatest I (open_meet T (interior_open I A) (interior_open I B))).
    intros x w. exact (interior_below I A x w.1, interior_below I B x w.2).
Defined.

Definition discrete_interiors (X : Type) : Interiors (discrete X) :=
  {| interior := id (Subset X); interior_spec := λ A x ↦
       (λ a ↦ open_neighborhood (discrete X) (U := A) One.pt a, neighborhood_point) |}.

Definition interiors_from_small_neighborhoods@{x p o +} {X : Type@{x}} (T : Topology@{x o p _ _ _ _ _ _ _} X)
  (small : ∏ (A : Subset@{x p} X) x, Small@{p _ _} (neighborhood T x A)) : Interiors T.
Proof.
  refine '{| interior := λ A x ↦ {| hProp.type := small_carrier (small A x); hProp.witness := _ |}; interior_spec := _ |}.
  - intros a b. apply (equiv_injective (small_equiv (small A x))). apply (hProp.witness (neighborhood T x A)).
  - intros A x. exact (eqv (small_equiv (small A x)),eqvInv (small_equiv (small A x))).
Defined.

Definition interiors_from_decisions {X} (T : Topology X)
  (dec : ∏ (A : Subset X) x, isDec (neighborhood T x A)) : Interiors T :=
  {| interior := λ A x ↦ decided_truth _ (dec A x);
     interior_spec := λ A x ↦ decided_truth_spec _ (dec A x) |}.

Definition classical_interiors {X} (l : LEM) (T : Topology X) : Interiors T :=
  interiors_from_decisions T (λ A x ↦ l (neighborhood T x A)).

Definition closed_join {X} (T : Topology X) {A B : Subset X}
  (a : closed T A) (b : closed T B) : closed T (A ∪ B).
Proof.
  exact (transport (λ U ↦ hProp.type (is_open T U)) (not_join A B)⁻¹%_eq (open_meet T a b)).
Defined.

Definition closed_complement {X} (d : DNE) (T : Topology X) {U : Subset X}
  (u : is_open T U) : closed T (complement U).
Proof. exact (transport (λ V ↦ hProp.type (is_open T V)) (complement_involution d U)⁻¹%_eq u). Defined.

(** Intersection of all small closed supersets, in the universe of that quantification. *)
Definition in_closure {X} (T : Topology X) (A : Subset X) (x : X) : hProp :=
  forall_hprop (λ V : Subset X ↦ forall_hprop (λ _ : closed T V ↦ forall_hprop (λ _ : A ⊆ V ↦ V x))).

(** The negative formula gives an endomorphism of the original powerset.
    Its agreement with the intersection definition is proved in closure_as_intersection. *)
Definition closure {X} {T : Topology X} (I : Interiors T) (A : Subset X) : Subset X :=
  complement (interior I (complement A)).

Definition closure_above {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  A ⊆ closure I A := λ x a n ↦ interior_below I _ x n a.

Definition closure_monotone {X} {T : Topology X} (I : Interiors T) {A B : Subset X}
  (s : A ⊆ B) : closure I A ⊆ closure I B :=
  complement_reverse (interior_monotone I (complement_reverse s)).

Definition closure_closed {X} (d : DNE) {T : Topology X} (I : Interiors T) (A : Subset X) :
  closed T (closure I A) := closed_complement d T (interior_open I _).

Definition closure_least {X} (d : DNE) {T : Topology X} (I : Interiors T) {A V : Subset X}
  (v : closed T V) (s : A ⊆ V) : closure I A ⊆ V :=
  λ x c ↦ d (V x) (λ n ↦ c (interior_greatest I v (complement_reverse s) x n)).

Definition closure_as_intersection {X} (d : DNE) {T : Topology X} (I : Interiors T)
  (A : Subset X) (x : X) :
  closure I A x ↔ in_closure T A x.
Proof.
  refine '(_, _).
  - intros c V v s. exact (closure_least d I v s x c).
  - intro h. exact (h (closure I A) (closure_closed d I A) (closure_above I A)).
Defined.

Definition closure_fixed {X} (d : DNE) {T : Topology X} (I : Interiors T) (V : Subset X) :
  closed T V ↔ (closure I V = V).
Proof.
  refine '((λ v ↦ subset_ext _ _ (closure_least d I v (subset_refl V)) (closure_above I V)), _).
  intro p. exact (transport (λ A ↦ hProp.type (closed T A)) p (closure_closed d I V)).
Defined.

Definition closure_idempotent {X} {T : Topology X} (I : Interiors T) (A : Subset X) :
  closure I (closure I A) = closure I A.
Proof.
  apply subset_ext.
  - intros x c n. apply c. exact (interior_greatest I (A := complement (closure I A))
      (interior_open I (complement A)) (λ _ b k ↦ k b) x n).
  - exact (closure_above I (closure I A)).
Defined.

Definition closure_join {X} (d : DNE) {T : Topology X} (I : Interiors T) (A B : Subset X) :
  closure I (A ∪ B) = closure I A ∪ closure I B.
Proof.
  apply subset_ext.
  - apply (closure_least d I (closed_join T (closure_closed d I A) (closure_closed d I B))).
    intros x w. refine '(PropTrunc_rec PropTrunc_isprop _ w). intros [a|b].
    + exact (ptr (Sum.inl (closure_above I A x a))).
    + exact (ptr (Sum.inr (closure_above I B x b))).
  - intros x w. refine '(PropTrunc_rec (hProp.witness (closure I (A ∪ B) x)) _ w). intros [a|b].
    + exact (closure_monotone I (A := A) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inl t)) x a).
    + exact (closure_monotone I (A := B) (B := A ∪ B) (λ _ t ↦ ptr (Sum.inr t)) x b).
Defined.

Definition closed_empty {X} (T : Topology X) : closed T empty :=
  open_local T _ (λ x _ ↦ local_intro (U := complement empty) (open_full T)
    One.pt (λ _ _ ↦ id _)).

Definition closed_full {X} (T : Topology X) : closed T full :=
  open_local T (complement full) (λ x n ↦ initial_to _ (n One.pt)).

Definition closure_empty {X} {T : Topology X} (I : Interiors T) : closure I empty = empty :=
  subset_ext (closure I empty) empty (λ x c ↦ c (interior_greatest I (closed_empty T) (subset_refl _) x (id _)))
    (closure_above I empty).

Definition boundary {X} {T : Topology X} (I : Interiors T) (A : Subset X) : Subset X :=
  closure I A ∩ closure I (complement A).

