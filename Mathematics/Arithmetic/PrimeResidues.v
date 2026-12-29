From HoTTM.Mathematics Require Export Arithmetic.Residues Arithmetic.FormalBezout Arithmetic.Primes Algebra.FiniteFields.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Local Opaque integer_add integer_neg integer_mul absolute.

(** A Bézout combination equal to one is independent of the sign chosen for a gcd. *)
Definition coprime (a b : Integer) := PropTrunc (∑ s t : Integer, of_nat 1=a ⊗ s ⊕ b ⊗ t).
Definition coprime_gcd_unit (a b : Integer) (d : BezoutGCD integer_ring a b) :
  coprime a b ↔ Divisibility.unit integer_ring (BezoutGCD.gcd d).
Proof.
  pose (g := BezoutGCD.gcd d). pose (s := BezoutGCD.left_coefficient d).
  pose (t := BezoutGCD.right_coefficient d). apply Sig.pair.
  - refine '(PropTrunc_rec (unit_is_prop integer_ring g) _). intros [u [v p]].
    exact (transport (divides integer_ring g) p⁻¹%_eq (divides_sum g _ _
      (divides_multiple g a u (BezoutGCD.divides_left d)) (divides_multiple g b v (BezoutGCD.divides_right d)))).
  - intros [c h]. apply ptr. exists (s ⊗ c). exists (t ⊗ c).
    exact (h · ap (λ z ↦ z ⊗ c) (BezoutGCD.identity d) · FormalDifferences.integer_distrib_right _ _ c ·
      ap (λ z ↦ z ⊕ (b ⊗ t) ⊗ c) (integer_mul_assoc a s c) ·
      ap (integer_add (a ⊗ (s ⊗ c))) (integer_mul_assoc b t c))%_eq.
Defined.
Definition coprime_normalized_gcd (a b : Integer) :
  coprime a b ↔ (absolute (BezoutGCD.gcd (integer_bezout a b))=1).
Proof.
  pose (v := coprime_gcd_unit a b (integer_bezout a b)).
  exact ((λ c ↦ integer_unit_abs _ (v.1 c)),(λ p ↦ v.2 (unit_of_abs_one _ p))).
Defined.

(** @math [4.3.20] A residue is invertible exactly when its representative is coprime to the modulus. *)
Definition residue_unit_coprime (m : ℕ) (nz : unequal m 0) (a : Integer) :
  Divisibility.unit (residue_ring m) (residue m a) ↔ coprime a (of_nat m).
Proof.
  apply Sig.pair.
  - intros [c p]. refine '(PropTrunc_rec prop_trunc_is_prop _
      (quotient_surjective (modular_congruence m) c)). intro v.
    pose (s := Fiber.point v).
    pose (e := (p · ap (residue_mul m (residue m a)) (Fiber.eq v)⁻¹%_eq)%_eq :
              residue m (of_nat 1)=residue m (a ⊗ s)).
    pose (q := (congruence_shift m _ _).1 ((residue_effective m nz _ _).1 e)).
    exact (ptr (s,(q.1,q.2))).
  - refine '(PropTrunc_rec (unit_is_prop (residue_ring m) _) _).
    intros [s [t p]]. exists (residue m s).
    exact ((residue_effective m nz _ _).2 ((congruence_shift m _ _).2 (t,p))).
Defined.
Definition totient (m : ℕ) (nz : unequal m 0) : ℕ :=
  cardinal (finite_units (residue_ring m) (finite_residues m nz)).

Definition prime_coprime (p : ℕ) (pr : natural_prime p) (a : Integer)
  (nd : divides integer_ring (of_nat p) a → Zero) : coprime a (of_nat p).
Proof.
  pose (d := integer_bezout a (of_nat p)). pose (g := BezoutGCD.gcd d).
  pose (c := BezoutGCD.divides_right d). apply (coprime_gcd_unit _ _ d).2.
  elim ((natural_prime_irreducible p pr).2.2 g c.1 c.2) using Sum.Sum_rect.
  - exact (id _).
  - intros [v h]. apply disprove. apply nd.
    refine '(divides_trans integer_ring (of_nat p) g a _ (BezoutGCD.divides_left d)).
    exists v. exact ((integer_mul_one g)⁻¹ · ap (integer_mul g) h · (integer_mul_assoc g c.1 v)⁻¹ ·
      ap (λ z ↦ z ⊗ v) c.2⁻¹%_eq)%_eq.
Defined.

(** @math [4.3.30] Modulo a prime, every nonzero class is a unit. *)
Definition prime_residue_field (p : ℕ) (pr : natural_prime p) : FieldStructure (residue_ring p).
Proof.
  pose (nz := NaturalArithmetic.greater_one_nonzero pr.1).
  refine 'FieldStructure.literal {| nontrivial := _; invert_nonzero := _ |}.
  - intro h. apply (succ_ne_zero (n:=0)). refine '(bounded_residue_unique p 1 0 pr.1 _ ((residue_effective p nz _ _).1 h)).
    exact (Nat.succ pr.1.1,pr.1.2).
  - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := unequal z (residue p (of_nat 0)) → Divisibility.unit (residue_ring p) z;
      witness := forall_prop (λ _ ↦ unit_is_prop (residue_ring p) z) |}) _).
    intros a h. apply (residue_unit_coprime p nz a).2.
    apply (prime_coprime p pr a). intro d. exact (h ((mod_zero_iff p nz a).2 d)).
Defined.
