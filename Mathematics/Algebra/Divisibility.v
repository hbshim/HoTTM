From HoTTM.Mathematics Require Export Algebra.CommutativeRings.

(** Divisibility in a commutative ring. A divisibility witness records the
    cofactor. For a nonzero divisor in a domain that cofactor is unique. *)

Definition divides (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  ∑ c, b = CommutativeRing.mul R a c.
Definition unit (R : CommutativeRing) (a : CommutativeRing.carrier R) :=
  divides R a (CommutativeRing.one R).
(** @math [3.3.10] Differ by a specified unit factor. *)
Definition associated (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  ∑ u, unit R u × (a = CommutativeRing.mul R u b).
(** @math [3.3.20] A nonzero nonunit whose factorizations have a unit factor. *)
Definition irreducible (R : CommutativeRing) (p : CommutativeRing.carrier R) :=
  ((p = CommutativeRing.zero R) → Zero) × ((unit R p → Zero) ×
  (∏ a b, p = CommutativeRing.mul R a b → Sum (unit R a) (unit R b))).
Definition prime (R : CommutativeRing) (p : CommutativeRing.carrier R) :=
  ((p = CommutativeRing.zero R) → Zero) × ((unit R p → Zero) ×
  (∏ a b, divides R p (CommutativeRing.mul R a b) → Sum (divides R p a) (divides R p b))).

Definition divides_refl (R : CommutativeRing) (a : CommutativeRing.carrier R) :
  divides R a a := (CommutativeRing.one R,(CommutativeRing.mul_one R a)⁻¹%_eq).
Definition divides_trans (R : CommutativeRing) (a b c : CommutativeRing.carrier R)
  (h : divides R a b) (k : divides R b c) : divides R a c :=
  (CommutativeRing.mul R h.1 k.1,
    (k.2 · ap (λ t ↦ CommutativeRing.mul R t k.1) h.2 · CommutativeRing.mul_assoc R a h.1 k.1)%_eq).
Definition one_unit (R : CommutativeRing) : unit R (CommutativeRing.one R) :=
  divides_refl R (CommutativeRing.one R).

Prod Inductive IntegralDomainStructure (R : CommutativeRing) :=
  nontrivial : (CommutativeRing.one R = CommutativeRing.zero R) → Zero;
  cancel : ∏ a, ((a = CommutativeRing.zero R) → Zero) →
    ∏ x y, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x=y.

(** @math [3.3.30] A common divisor expressed as a linear combination. *)
Prod Inductive BezoutGCD (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  gcd : CommutativeRing.carrier R;
  divides_left : divides R gcd a;
  divides_right : divides R gcd b;
  left_coefficient : CommutativeRing.carrier R;
  right_coefficient : CommutativeRing.carrier R;
  identity : gcd = CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
                                         (CommutativeRing.mul R b right_coefficient).

Definition associate_symmetric (R : CommutativeRing) (a b : CommutativeRing.carrier R)
  (h : associated R a b) : associated R b a.
Proof.
  elim h using Sig.Sig_rect. intros u [[v inverse_law] e]. exists v. apply Sig.pair.
  - exists u. exact (inverse_law · CommutativeRing.mul_comm R u v)%_eq.
  - refine '((CommutativeRing.mul_one R b)⁻¹ · CommutativeRing.mul_comm R b _ ·
      ap (λ z ↦ CommutativeRing.mul R z b) (inverse_law · CommutativeRing.mul_comm R u v)%_eq ·
      CommutativeRing.mul_assoc R v u b · ap (CommutativeRing.mul R v) e⁻¹%_eq)%_eq.
Defined.
