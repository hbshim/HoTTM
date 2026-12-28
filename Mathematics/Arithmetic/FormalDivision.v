From HoTTM.Mathematics Require Export Arithmetic.FormalDifferences.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Import NaturalIdentities Balance.

(** Euclidean division, including a nonnegative remainder for a negative
    dividend. Dividing the predecessor of its magnitude avoids a separate
    exact-divisibility exception in the negative case. *)

Local Definition negative_division (n d : N) :
  ∑ q : Integer, ∑ r : N, (integer_neg (of_nat (Nat.succ n)) = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d).
Proof.
  elim (natural_division n d) using Sig.Sig_rect. intros q [r [eqn [t bound]]].
  exists (integer_neg (of_nat (Nat.succ q))). exists t. apply Sig.pair.
  - apply (@Quotient.cocone Difference balanced).
    unfold balanced. cbn [product_pair sum_pair neg_pair Sig.pr1 Sig.pr2].
    change ((0+((Nat.succ d)*(Nat.succ q)+0*0+0)) = ((Nat.succ d)*0+0*(Nat.succ q)+t)+Nat.succ n).
    rewrite (mul_succ (Nat.succ d) q). rewrite eqn.
    rewrite (add_succ (((Nat.succ d)*0+0*(Nat.succ q))+t) ((Nat.succ d)*q+r)).
    change (Nat.succ (d + (Nat.succ d)*q + 0*0 + 0) = Nat.succ ((((Nat.succ d)*0+0*(Nat.succ q))+t) + ((Nat.succ d)*q+r))).
    apply (ap Nat.succ). lhs ((r+t)+(Nat.succ d)*q).
    + exact (ap (λ u ↦ u + (Nat.succ d)*q + 0*0 + 0) (ap nat_pred bound)⁻¹%_eq ·
             add_zero (((r+t)+(Nat.succ d)*q)+0) · add_zero ((r+t)+(Nat.succ d)*q))%_eq.
    + polynomial.
  - exists r. exact (ap Nat.succ (add_comm t r) · bound)%_eq.
Defined.

Definition division_by_positive (a : Integer) (d : N) :
  ∑ q : Integer, ∑ r : N, (a = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d).
Proof.
  revert a. refine '(integer_sign_cases (λ a ↦ ∑ q : Integer, ∑ r : N,
    (a=of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d)) _ _).
  - intro n. elim (natural_division n d) using Sig.Sig_rect. intros q [r [p h]].
    exists (of_nat q). exists r. apply Sig.pair.
    + exact (ap of_nat p · of_nat_add _ _ · ap (λ t ↦ t ⊕ of_nat r) (of_nat_mul _ _))%_eq.
    + exact h.
  - intros [|n].
    + exists (of_nat 0). exists 0. apply Sig.pair.
      * balance.
      * exists d. exact (refl _).
    + exact (negative_division n d).
Defined.

Definition integer_division (a b : Integer) (nz : (b=of_nat 0) → Zero) :
  ∑ q : Integer, ∑ r : N, (a=b ⊗ q ⊕ of_nat r) × nat_lt r (absolute b).
Proof.
  revert nz. revert b. refine '(integer_sign_cases (λ b ↦ ((b=of_nat 0) → Zero) →
    ∑ q : Integer, ∑ r : N, (a=b ⊗ q ⊕ of_nat r) × nat_lt r (absolute b)) _ _).
  - intros [|d] h.
    + exact (initial_to _ (h (refl _))).
    + rewrite (abs_nat (Nat.succ d)). exact (division_by_positive a d).
  - intros [|d] h.
    + exact (initial_to _ (h (refl _))).
    + rewrite (abs_neg_nat (Nat.succ d)). elim (division_by_positive a d) using Sig.Sig_rect.
      intros q [r [p bound]]. exists (integer_neg q). exists r. apply Sig.pair.
      * rewrite (neg_mul (of_nat (Nat.succ d)) (integer_neg q)). rewrite (mul_neg (of_nat (Nat.succ d)) q).
        rewrite (neg_neg (of_nat (Nat.succ d) ⊗ q)). exact p.
      * exact bound.
Defined.
