(** Executable signed division. This client needs only the signed integers.
    [EuclideanDomain] certifies the result against the existing arithmetic. *)
From HoTTM.Mathematics.Arithmetic Require Export Integers.
Local Open Scope nat_scope.
Local Open Scope integer_scope.

Module Division.
  (** For the positive divisor [succ d], the counter holds
      [n = (succ d) q + r] and [r + t = d]. When [t] runs out,
      the next successor increments the quotient and resets both counters. *)
  Prod Inductive Counter :=
    quotient : ℕ;
    remainder : ℕ;
    complement : ℕ.

  Definition step (d : ℕ) (c : Counter) : Counter.
  Proof.
    destruct c as [q r [|t]].
    - exact (Counter.literal {| quotient := Nat.succ q; remainder := 0; complement := d |}).
    - exact (Counter.literal {| quotient := q; remainder := Nat.succ r; complement := t |}).
  Defined.

  Definition count (n d : ℕ) : Counter :=
    Nat.Nat_rect (λ _ ↦ Counter)
      (Counter.literal {| quotient := 0; remainder := 0; complement := d |})
      (λ _ ↦ step d) n.

  Definition natural (n d : ℕ) : ℤ × ℕ :=
    let c := count n d in (Integer.of_nat (Counter.quotient c), Counter.remainder c).

  (** For [-(n+1)] divide [n]. The quotient is [-(q+1)] and the
      remainder is [t]. This covers exact multiples without a zero test. *)
  Definition by_positive (a : ℤ) (d : ℕ) : ℤ × ℕ.
  Proof.
    destruct a as [|[n|n]].
    - exact (natural 0 d).
    - exact (natural (Nat.succ n) d).
    - pose (c := count n d).
      exact (Integer.signed (Integer.negative (Counter.quotient c)), Counter.complement c).
  Defined.

  Definition signed_nonzero (b : Integer.Nonzero) : Integer.signed b = 0 → Zero :=
    λ p ↦ transport (Integer.Integer_rect (λ _ ↦ Type) Zero (λ _ ↦ One)) p One.pt.

  (** @math [4.1.10] Signed quotient, natural remainder. The divisor must be nonzero. *)
  Definition divmod (a b : ℤ) (nz : b = 0 → Zero) : ℤ × ℕ.
  Proof.
    destruct b as [|[d|d]].
    - exact (Zero_rect (λ _ ↦ ℤ × ℕ) (nz (refl _))).
    - exact (by_positive a d).
    - pose (v := by_positive a d). exact (-v.1, v.2).
  Defined.
End Division.
