(** The combined import leaves the formal differences qualified and does
    not open an arithmetic scope. *)
From HoTTM.Mathematics Require Import Arithmetic.
Fail Check integer_domain.
Fail Check of_nat.
Fail Check difference.
Fail Check signed.
Fail Check divmod.
Fail Check cons.
Fail Check (X + 1).
Fail Check (⟦0; 1⟧).

Example signed_coercion (n : ℕ) : (n : ℤ) = Integer.of_nat n := refl _.
Example constant_coercion (n : ℕ) :
  (n : ℤ[X]) = Polynomial.constant (Integer.of_nat n) := refl _.

Local Open Scope polynomial_scope.
Definition mixed (n : ℕ) (z : ℤ) : ℤ[X] := n + z * X.
Example linear : mixed 2 (-3) = ⟦2; -3; 0⟧ := refl _.
Example expansion : (X + 2) * (X - 3) = ⟦-6; -1; 1⟧ := refl _.
Example evaluation : eval ((X + 2) * (X - 3)) 4 = 6%Z := refl _.
Example index (p : ℤ[X]) (i : ℕ) : coeff p (i + 1) = coeff p (i + 1)%nat := refl _.
Fail Check (coeff X (-1)).
Fail Check (λ z : ℤ ↦ coeff X z).
Fail Check (λ z : ℤ ↦ X ^ z).

(** Induct on the mathematical presentation, including the last coefficient. *)
Example add_zero_by_induction (p : ℤ[X]) : p + 0 = p.
Proof.
  elim p using Polynomial.rect.
  - exact (refl _).
  - intros a q ih. rewrite (Polynomial.add_cons a q 0).
    change (Polynomial.cons (a + 0)%Z (q + 0) = Polynomial.cons a q).
    rewrite (Integer.add_zero a). exact (ap (Polynomial.cons a) ih).
Defined.

(** The reverse import order is exercised by ArithmeticTransfer. *)
From HoTTM Require Import FundamentalTheoremOfArithmetic FermatLittleTheorem.
Example formal_embedding (n : ℕ) : (of_nat n : Integer) = difference n 0 := refl _.
Example old_carrier : CommutativeRing.carrier integer_ring = Integer := refl _.
Example residue_carrier (n : ℕ) : CommutativeRing.carrier (residue_ring n) = Residue n := refl _.
