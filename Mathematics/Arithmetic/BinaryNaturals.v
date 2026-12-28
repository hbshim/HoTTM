From HoTTM.Mathematics Require Export Arithmetic.NaturalArithmetic.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Unary and binary representations of a natural number. The digit reader
    uses only constructors and arithmetic; the identification belongs here. *)
Module BinaryNaturals.
  Import RocqNumberBridge.BinaryDigits.

  Fixpoint positive_value (p : BinPositive) : ℕ :=
    match p with
    | binOne => 1
    | binEven q => positive_value q + positive_value q
    | binOdd q => Nat.succ (positive_value q + positive_value q)
    end.

  Definition value (x : BinNat) : ℕ :=
    match x with binZero => 0 | binPos p => positive_value p end.

  Fixpoint of_natural (n : ℕ) : BinNat :=
    match n with Nat.zero => binZero | Nat.succ m => successor (of_natural m) end.

  Local Definition double (x : BinNat) :=
    match x with binZero => binZero | binPos p => binPos (binEven p) end.

  Lemma of_natural_double (n : ℕ) : of_natural (n+n) = double (of_natural n).
  Proof.
    induction n as [|n ih].
    - exact (refl _).
    - change (successor (of_natural (n + Nat.succ n)) = double (successor (of_natural n))).
      rewrite (add_succ n n).
      change (successor (successor (of_natural (n+n))) = double (successor (of_natural n))).
      rewrite ih. destruct (of_natural n); exact (refl _).
  Defined.

  Lemma positive_successor_value (p : BinPositive) :
    positive_value (positive_succ p) = Nat.succ (positive_value p).
  Proof.
    induction p as [|p ih|p ih].
    - exact (refl _).
    - exact (refl _).
    - cbn. rewrite ih. exact (ap Nat.succ (add_succ _ _)).
  Defined.

  Lemma value_of_natural (n : ℕ) : value (of_natural n) = n.
  Proof.
    induction n as [|n ih].
    - exact (refl _).
    - refine '(Eq.concat _ (ap Nat.succ ih)).
      change (value (successor (of_natural n)) = Nat.succ (value (of_natural n))).
      destruct (of_natural n) as [|p] > [exact (refl _) | exact (positive_successor_value p)].
  Defined.

  Lemma of_natural_value (x : BinNat) : of_natural (value x) = x.
  Proof.
    destruct x as [|p].
    - exact (refl _).
    - induction p as [|p ih|p ih].
      + exact (refl _).
      + exact ((of_natural_double (positive_value p) · ap double ih)%_eq).
      + exact (ap successor ((of_natural_double (positive_value p) · ap double ih)%_eq)).
  Defined.

  Definition encoding : ℕ ≃ BinNat :=
    equivalence_from_inverses of_natural value (λ n ↦ (value_of_natural n)⁻¹%_eq) of_natural_value.
  Definition carrier_identity : ℕ = BinNat := ua encoding.
End BinaryNaturals.
