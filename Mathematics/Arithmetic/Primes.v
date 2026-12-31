From HoTTM.Mathematics Require Export Arithmetic.FormalDifferences.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Local Opaque integer_add integer_mul integer_neg of_nat absolute.

Local Definition irreducible_abs_factors : ∏ p : Integer, irreducible integer_ring p →
  ∏ a b : N, absolute p=a*b → Sum (a=1) (b=1).
Proof.
  pose (abs_unit := integer_unit_abs).
  refine '(integer_sign_cases (λ p ↦ irreducible integer_ring p →
    ∏ a b : N, absolute p=a*b → Sum (a=1) (b=1)) _ _).
  - intros n h a b e. pose (p := ((abs_nat n)⁻¹ · e)%_eq).
    elim (h.2.2 (of_nat a) (of_nat b) (ap of_nat p · of_nat_mul a b)%_eq) using Sum.Sum_rect.
    + intro u. exact (Sum.inl ((abs_nat a)⁻¹ · abs_unit _ u)%_eq).
    + intro u. exact (Sum.inr ((abs_nat b)⁻¹ · abs_unit _ u)%_eq).
  - intros n h a b e. pose (p := ((abs_neg_nat n)⁻¹ · e)%_eq).
    elim (h.2.2 (integer_neg (of_nat a)) (of_nat b)
      (ap integer_neg (ap of_nat p · of_nat_mul a b)%_eq · (neg_mul _ _)⁻¹)%_eq) using Sum.Sum_rect.
    + intro u. exact (Sum.inl ((abs_neg_nat a)⁻¹ · abs_unit _ u)%_eq).
    + intro u. exact (Sum.inr ((abs_nat b)⁻¹ · abs_unit _ u)%_eq).
Defined.

Definition abs_irreducible_prime (p : Integer) (h : irreducible integer_ring p) : natural_prime (absolute p).
Proof.
  apply Sig.pair.
  - exact (greater_than_one _ (λ e ↦ h.1 (abs_zero p e)) (λ e ↦ h.2.1 (unit_of_abs_one p e))).
  - intros d [k e]. elim (irreducible_abs_factors p h d k e) using Sum.Sum_rect.
    + intro v. exact (Sum.inl v).
    + intro v. exact (Sum.inr (e · ap (nat_mul d) v · mul_one d)⁻¹%_eq).
Defined.

Definition natural_prime_irreducible (n : N) (h : natural_prime n) : irreducible integer_ring (of_nat n).
Proof.
  pose (unit_at_one := unit_of_abs_one).
  apply Sig.pair.
  - intro e. exact (greater_one_nonzero h.1 (of_nat_injective n 0 e)).
  - apply Sig.pair.
    + intro u. exact (greater_one_nonunit h.1 ((abs_nat n)⁻¹ · integer_unit_abs _ u)%_eq).
    + intros a b e. pose (p := ((abs_nat n)⁻¹ · ap absolute e · abs_mul a b)%_eq).
      elim (h.2 (absolute a) (absolute b,p)) using Sum.Sum_rect.
      * intro k. exact (Sum.inl (unit_at_one a k)).
      * intro k. apply Sum.inr. apply unit_at_one.
        apply (cancel_natural_mul n (greater_one_nonzero h.1)).
        exact (ap (λ t ↦ t * absolute b) k⁻¹%_eq · p⁻¹ · (mul_one n)⁻¹)%_eq.
Defined.

Definition abs_associated (a b : Integer) (h : associated integer_ring a b) : absolute a = absolute b :=
  (ap absolute h.2.2 · abs_mul h.1 b ·
   ap (λ t ↦ t * absolute b) (integer_unit_abs _ h.2.1) · add_zero (absolute b))%_eq.
