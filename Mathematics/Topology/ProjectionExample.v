(** * A product projection that is not closed

    Zero is the limit point and successors are the finite points.
    A tail contains zero and every finite point beyond its cutoff.
    Over the discrete natural numbers the complementary initial segments
    form a closed subset of the product. Its projection misses only zero. *)
From HoTTM.Mathematics.Topology Require Export Products.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.
(* This concrete model and its finite points live in Set. Minimization
   avoids 14 auxiliary levels in natural_set alone. *)
Local Set Universe Minimization ToSet.
Local Open Scope subset_scope.
Local Notation N := Nat.Nat@{Set}.
Local Notation O := Nat.zero.
Local Notation S := Nat.succ.

Local Fixpoint above (a n : N) : HProp@{Set} :=
  match a, n with O, _ => unit_prop | S _, O => empty_prop | S b, S m => above b m end.

Local Fixpoint above_refl (n : N) : above n n :=
  match n return above n n with O => One.pt | S m => above_refl m end.

Local Fixpoint not_above_next (n : N) : above (S n) n → 0 :=
  match n return above (S n) n → 0 with O => id _ | S m => not_above_next m end.

Local Definition above_stable (a : N) : ∏ n, (¬ ¬ above a n) → above a n.
Proof.
  elim a using Nat.Nat_rect.
  - exact (λ _ _ ↦ One.pt).
  - intros i ih [|j].
    + exact (λ nn ↦ nn (id _)).
    + exact (ih j).
Defined.

Local Definition natural_set : is_set N.
Proof.
  refine '(@set_of_reflexive_prop_relation N (λ n m ↦ HProp.carrier (and (above n m) (above m n)))
    (λ n ↦ (above_refl n,above_refl n)) (λ n m ↦ HProp.witness (and _ _)) _).
  intro n. elim n using Nat.Nat_rect.
  - intros [|m] w. exact (refl _). exact (initial_to _ w.2).
  - intros k ih [|m] w. exact (initial_to _ w.1). exact (ap S (ih m w)).
Defined.

Local Fixpoint largest (a b : N) : N :=
  match a, b with O, n => n | n, O => n | S i, S j => S (largest i j) end.

Local Definition largest_below (a b n : N) : above (largest a b) n → above a n × above b n.
Proof.
  revert b n. elim a using Nat.Nat_rect.
  - exact (λ b n t ↦ (One.pt,t)).
  - intros k ih [|b] n.
    + exact (λ t ↦ (t,One.pt)).
    + elim n using Nat.Nat_rect.
      * exact (initial_to _).
      * intros m _. exact (ih b m).
Defined.

Local Definition tail (i n : N) : HProp@{Set} :=
  Nat.Nat_rect (λ _ ↦ HProp@{Set}) unit_prop (λ m _ ↦ above i m) n.

Local Definition T := generated_topology tail.
Local Fixpoint bound (m : FiniteMeet N) : N :=
  match m with meet_unit => O | meet_generator i => i | meet_pair u v => largest (bound u) (bound v) end.

Local Definition tail_meet (m : FiniteMeet N) : ∏ n, above (bound m) n → finite_meet tail m (S n).
Proof.
  elim m using FiniteMeet_rect.
  - exact (λ _ _ ↦ One.pt).
  - exact (λ i n ↦ id _).
  - intros u hu v hv n h. pose (t := largest_below _ _ n h). exact (hu n t.1,hv n t.2).
Defined.

Local Definition D := discrete N.
Local Definition C : Subset (N × N) := λ z ↦ ¬ tail z.2 z.1.

Local Definition projection_example_closed : closed (binary_product T D) C.
Proof.
  apply (open_local (binary_product T D)). intros [x n] nn.
  assert (a : tail n x).
  { revert nn. elim x using Nat.Nat_rect. exact (λ _ ↦ One.pt). intros m _. exact (above_stable n m). }
  refine '(local_intro (U := complement C) (x := (x,n))
    (rectangle_open T D (generator_open tail n) (V := singleton natural_set n) One.pt) (a,refl n) _).
  intros [z i] w k. exact (k (transport (λ j ↦ HProp.carrier (tail j z)) w.2⁻¹%_eq w.1)).
Defined.

Local Definition finite_in_image (n : N) : direct_image Sig.pr1 C (S n) :=
  ptr {| Fiber.point := ((S n,S n),not_above_next n); Fiber.eq := refl _ |}.

Local Definition limit_outside_image : direct_image Sig.pr1 C O → 0.
Proof.
  intro t. refine '(PropTrunc_rec (HProp.witness empty_prop) _ t). intros [[[x n] c] p].
  exact (c (transport (λ m ↦ HProp.carrier (tail n m)) p⁻¹%_eq One.pt)).
Defined.

Definition product_projection_not_closed : closed_map (binary_product T D) T Sig.pr1 → 0.
Proof.
  intro k. pose (u := k C projection_example_closed).
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (u O limit_outside_image)). intros [m [_ s]].
  exact (s (S (bound m)) (tail_meet m _ (above_refl _)) (finite_in_image (bound m))).
Defined.

