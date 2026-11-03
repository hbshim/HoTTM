Require Export HoTTM.Identity.

Declare Scope nat_scope.
Local Open Scope nat_scope.

Reserved Notation "n '<' m" (at level 70, no associativity).
Reserved Notation "n '≤' m" (at level 70, no associativity).
Reserved Notation "n '>' m" (at level 70, no associativity).
Reserved Notation "n '≥' m" (at level 70, no associativity).
Notation "'¬' A" := (A → 𝟘) (at level 35, right associativity).

Inductive NaturalNumber : Type :=
| zero : NaturalNumber
| succ : NaturalNumber → NaturalNumber.

(* DOUBLE-STRUCK CAPITAL N 002115 *)
Notation "'ℕ'" := NaturalNumber.

Local Notation S := succ.
Local Notation "'0'" :=   zero.
Local Notation "'1'" :=   (S 0).
Local Notation "'2'" :=   (S (S 0)).
Local Notation "'3'" :=   (S (S (S 0))).
Local Notation "'4'" :=   (S (S (S (S 0)))).
Local Notation "'5'" :=   (S (S (S (S (S 0))))).
Local Notation "'6'" :=   (S (S (S (S (S (S 0)))))).
Local Notation "'7'" :=   (S (S (S (S (S (S (S 0))))))).
Local Notation "'8'" :=   (S (S (S (S (S (S (S (S 0)))))))).
Local Notation "'9'" :=   (S (S (S (S (S (S (S (S (S 0))))))))).
Local Notation "'10'" :=  (S (S (S (S (S (S (S (S (S (S 0)))))))))).

Fixpoint natAdd n m :=
  match n with
  | 0 => m
  | S l => S (l + m)
  end
where "n + m" := (natAdd n m) : nat_scope.

Definition NatLE (n m: ℕ) : Type := ∑ (l:ℕ), ((natAdd n l) = m).
Infix "≤" := NatLE : nat_scope.

Notation "n '>' m" := (¬ (n ≤ m)): nat_scope.

Fixpoint natLE (n m: ℕ) : (n ≤ m) ∐ (n > m).
Proof.
  elim m. apply inl. unfold NatLE. elim n. refine '(pair 0  _). cbv. exact (refl 0).
  intros n' H. elim H. Abort.

Definition NatLT (n m: ℕ) := ((S n) ≤ m).
Infix "<" := NatLT : nat_scope.

Fixpoint natLT (n m:ℕ) : Type :=
  match n, m with
  | 0, S _ => 𝟙
  | 0, 0 | S _, 0 => 𝟘
  | S n', S m' => (natLT n' m')
  end.

Notation "n > m" := (m < n).
Notation "n '≤' m" := ((n < m) + (n = m)).
Notation "n '≥' m" := ((n > m) + (n = m)).


Inductive BinPositive : Type :=
| binOne : BinPositive
| binEven : BinPositive → BinPositive (* p ↦ 2p *)
| binOdd : BinPositive → BinPositive. (* p ↦ 2p+1 *)

Inductive BinNat : Type :=
| binZero : BinNat
| binPos : BinPositive → BinNat.

Declare Scope binNat_scope.
Delimit Scope binNat_scope with binNat.
Bind Scope binNat_scope with BinNat.

Number Notation BinNat N.of_num_uint N.to_num_uint
  (via N mapping [
       binZero => N0,
       binPos  => Npos,
       binOne  => xH,
       binEven => x0,
       binOdd  => xI
  ]) : binNat_scope.



Goal ∏ (n m:ℕ), ((n ≤ m) → 𝟘) ↔ (n > m).
