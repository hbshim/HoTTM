(** Certification of the direct quotient and remainder on signed integers. *)
From HoTTM.Mathematics.Arithmetic Require Export Division IntegerComparison.
From HoTTM.Mathematics.Arithmetic Require Import FormalDivision.
Import Division.
Local Open Scope nat_scope.

Module Euclidean.
  (** Count complete blocks, then the last partial block. This proves
      agreement with the old [natural_division] without executing its
      strong induction or its equality transports in the new algorithm. *)
  Local Definition partial_block (n q d : ℕ)
    (start : count n d = Counter.literal {| quotient := q; remainder := 0; complement := d |}) :
    ∏ r t : ℕ, r + t = d →
      count (n + r) d = Counter.literal {| quotient := q; remainder := r; complement := t |}.
  Proof.
    intro r. elim r.
    - intros t h. rewrite (add_zero n). rewrite start.
      exact (ap (λ u ↦ Counter.literal {| quotient := q; remainder := 0; complement := u |}) h⁻¹%_eq).
    - intros k ih t h. rewrite (add_succ n k).
      exact (ap (step d) (ih (Nat.succ t) (add_succ k t · h)%_eq)).
  Defined.

  Local Definition whole_blocks (q d : ℕ) :
    count (nat_mul (Nat.succ d) q) d =
      Counter.literal {| quotient := q; remainder := 0; complement := d |}.
  Proof.
    elim q.
    - rewrite (mul_zero (Nat.succ d)). exact (refl _).
    - intros k ih. pose (n := nat_mul (Nat.succ d) k).
      refine '(ap (λ m ↦ count m d) (mul_succ (Nat.succ d) k ·
        add_comm (Nat.succ d) n · add_succ n d)%_eq · _)%_eq.
      exact (ap (step d) (partial_block n k d ih d 0 (add_zero d))).
  Defined.

  Definition count_spec (n d q r t : ℕ)
    (p : n = nat_mul (Nat.succ d) q + r) (h : Nat.succ r + t = Nat.succ d) :
    count n d = Counter.literal {| quotient := q; remainder := r; complement := t |} :=
    (ap (λ k ↦ count k d) p ·
      partial_block _ q d (whole_blocks q d) r t (ap nat_pred h))%_eq.

  Local Open Scope integer_scope.

  Definition natural_agreement (n d : ℕ) :
    divmod (Integer.of_nat n) (Integer.of_nat (Nat.succ d)) (signed_nonzero _) =
      (Integer.of_nat (natural_division n d).1, (natural_division n d).2.1).
  Proof.
    assert (embed : by_positive (Integer.of_nat n) d = natural n d).
    { destruct n. all: exact (refl _). }
    refine '(embed · _)%_eq.
    elim (natural_division n d) using Sig.Sig_rect. intros q [r [p [t h]]].
    unfold natural. rewrite (count_spec n d q r t p h). exact (refl _).
  Defined.

  Definition valid (a b : ℤ) (v : ℤ × ℕ) :=
    (a = b * v.1 + Integer.of_nat v.2) × nat_lt v.2 (Integer.magnitude b).

  Local Definition natural_valid (n d : ℕ) :
    valid (Integer.of_nat n) (Integer.of_nat (Nat.succ d)) (natural n d).
  Proof.
    elim (natural_division n d) using Sig.Sig_rect. intros q [r [p [t h]]].
    unfold natural. rewrite (count_spec n d q r t p h).
    apply Sig.pair.
    - refine '(ap Integer.of_nat p · Integer.of_nat_add _ r · _)%_eq.
      apply (ap (λ z ↦ z + Integer.of_nat r)).
      exact (ap Integer.of_nat (Comparison.tail_mul (Nat.succ d) q)⁻¹%_eq ·
             Integer.of_nat_mul (Nat.succ d) q)%_eq.
    - exact (t,h).
  Defined.

  (** Adding back [t] after rounding a negative quotient down. *)
  Local Definition add_back (n t : ℕ) :
    -Integer.of_nat n = -Integer.of_nat (n + t)%nat + Integer.of_nat t.
  Proof.
    apply Comparison.injective.
    rewrite (Comparison.value_add (-Integer.of_nat (n + t)%nat) (Integer.of_nat t)).
    rewrite (Comparison.value_neg (Integer.of_nat n)).
    rewrite (Comparison.value_neg (Integer.of_nat (n + t)%nat)).
    rewrite (Comparison.value_of_nat n). rewrite (Comparison.value_of_nat (n + t)%nat).
    rewrite (Comparison.value_of_nat t).
    exact (@Quotient.cocone Difference balanced (0%nat,n)
      (t,((n+t)+0)%nat) (add_zero (n+t)%nat · add_comm n t)%_eq).
  Defined.

  Local Definition negative_valid (n d : ℕ) :
    valid (-Integer.of_nat (Nat.succ n)) (Integer.of_nat (Nat.succ d))
      (by_positive (-Integer.of_nat (Nat.succ n)) d).
  Proof.
    elim (natural_division n d) using Sig.Sig_rect. intros q [r [p [t h]]].
    change (valid (-Integer.of_nat (Nat.succ n)) (Integer.of_nat (Nat.succ d))
      (Integer.signed (Integer.negative (Counter.quotient (count n d))),
       Counter.complement (count n d))).
    rewrite (count_spec n d q r t p h). apply Sig.pair.
    - pose (D := Nat.succ d). pose (m := nat_mul D q).
      assert (round : (Nat.succ n + t)%nat = nat_mul D (Nat.succ q)).
      { exact (ap (λ k ↦ (Nat.succ k + t)%nat) p ·
          ap Nat.succ (add_assoc m r t) · (add_succ m (r+t)%nat)⁻¹ ·
          ap (nat_add m) h · add_comm m D · (mul_succ D q)⁻¹)%_eq. }
      exact (add_back (Nat.succ n) t ·
        ap (λ k ↦ -Integer.of_nat k + Integer.of_nat t)
          (round · (Comparison.tail_mul D (Nat.succ q))⁻¹)%_eq)%_eq.
    - exact (r, (ap Nat.succ (add_comm t r) · h)%_eq).
  Defined.

  Definition by_positive_valid (a : ℤ) (d : ℕ) :
    valid a (Integer.of_nat (Nat.succ d)) (by_positive a d).
  Proof.
    destruct a as [|[n|n]].
    - exact (natural_valid 0 d).
    - exact (natural_valid (Nat.succ n) d).
    - exact (negative_valid n d).
  Defined.

  Local Definition change_sign (d : ℕ) (q : ℤ) :
    Integer.of_nat (Nat.succ d) * q = -Integer.of_nat (Nat.succ d) * (-q).
  Proof. destruct q as [|[n|n]]. all: exact (refl _). Defined.

  (** @math [4.1.20] $a=bq+r$ with $0\le r<|b|$, even when $a<0$. *)
  Theorem divmod_valid (a b : ℤ) (nz : b = 0 → Zero) : valid a b (divmod a b nz).
  Proof.
    destruct b as [|[d|d]].
    - exact (initial_to _ (nz (refl _))).
    - exact (by_positive_valid a d).
    - pose (v := by_positive a d). pose (h := by_positive_valid a d).
      exact ((h.1 · ap (λ z ↦ z + Integer.of_nat v.2) (change_sign d v.1))%_eq, h.2).
  Defined.

  Definition remainder_bounds (a b : ℤ) (nz : b = 0 → Zero) :
    let r := (divmod a b nz).2 in (0 ≤ r)%nat × (r < Integer.magnitude b)%nat :=
    (((divmod a b nz).2, refl _), (divmod_valid a b nz).2).
End Euclidean.

(** A total natural measure, with the strict bound even at remainder zero.
    The integer instance supplies the stronger nonnegative remainder in
    [Division.divmod], whose second projection is already a natural. *)
Structure EuclideanDomainStructure (R : CommutativeRing) :=
  domain : IntegralDomainStructure R;
  measure : CommutativeRing.carrier R → ℕ;
  nondecrease : ∏ a b, (b = CommutativeRing.zero R → Zero) →
    nat_le (measure a) (measure (CommutativeRing.mul R a b));
  division : ∏ a b, (b = CommutativeRing.zero R → Zero) →
    ∑ q r, (a = CommutativeRing.add R (CommutativeRing.mul R b q) r) ×
           nat_lt (measure r) (measure b).

(** @math [4.1.30] Magnitude is the Euclidean size. *)
Definition integer_euclidean_domain : EuclideanDomainStructure SignedRing.ring.
Proof.
  refine '(@EuclideanDomainStructure.literal SignedRing.ring
    {| domain := SignedRing.domain;
       measure := Integer.magnitude;
       nondecrease := SignedRing.nondecrease;
       division := _ |}).
  intros a b nz.
  pose (v := divmod a b nz). pose (h := Euclidean.divmod_valid a b nz).
  exists v.1. exists (Integer.of_nat v.2). apply Sig.pair.
  - exact h.1.
  - exact (transport (λ k ↦ nat_lt k (Integer.magnitude b))
             (Integer.magnitude_of_nat v.2)⁻¹%_eq h.2).
Defined.

(** Reuse the signed counter and its proof on formal differences.
    Normalize only the inputs and embed the quotient. The natural remainder
    is already in the right form. This meets [integer_division]'s type
    without requiring its choice of witnesses to compute identically. *)
Module FormalDivision.
  Import Comparison.
  Local Open Scope formal_difference_scope.
  Local Open Scope integer_scope.

  Local Monomorphic Definition signed_result (a b : ℤ) :=
    ∑ v : ℤ × ℕ, Euclidean.valid a b v.
  Monomorphic Definition result (u v : Integer) :=
    ∑ q : Integer, ∑ r : ℕ, (u = v ⊗ q ⊕ of_nat r) × nat_lt r (absolute v).

  Local Monomorphic Definition reverse_zero : reverse old_zero Integer.zero := zero_graph.

  (** The dependent result needs the old equation and the bound against
      [absolute]. Transfer the equation on related endpoints. Only the
      proof of the bound changes along the magnitude path. *)
  Local Monomorphic Definition send u a (p : reverse u a) v b (q : reverse v b)
      (w : signed_result a b) : result u v.
  Proof.
    pose (x := w.1.1). pose (r := w.1.2).
    exists (value x). exists r. apply Sig.pair.
    - refine '(map (Param10_paths _ _ graph _ _ p _ _ _) w.2.1).
      refine '(add_graph _ _ _ _ _ (value_of_nat r)).
      exact (mul_graph b v q x (value x) (refl _)).
    - change (value b = v) in q.
      exact (transport (nat_lt r) ((absolute_value b)⁻¹ · ap absolute q)%_eq w.2.2).
  Defined.

  Local Monomorphic Definition result_graph u a (p : reverse u a) v b (q : reverse v b) :
    Param01.Rel (result u v) (signed_result a b) := mkParam01 (send u a p v b q).
  Trocq Use reverse reverse_zero empty_graph result_graph.
  Trocq Weakenings reverse empty_graph result_graph.
  (** Trocq supplies both normal forms and pulls the nonzero hypothesis
      back through the graph. Neither output projection inspects the proof. *)
  Monomorphic Definition division : ∏ u v : Integer, (v = old_zero → Zero) → result u v.
  Proof.
    trocq. intros a b nz. exact (divmod a b nz, Euclidean.divmod_valid a b nz).
  Defined.
End FormalDivision.
