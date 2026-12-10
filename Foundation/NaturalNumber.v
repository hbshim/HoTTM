Require Export HoTTM.Foundation.Set.
From Corelib.Init Require Decimal Number.
From Corelib.Numbers Require BinNums.
From HoTTM.Infra Require Import Number.
Import BasicTypes.Nat.

Local Open Scope nat_scope.


Definition decimalSucc (d : Decimal.uint) : Decimal.uint :=
  Decimal.rev (Decimal.Little.succ (Decimal.rev d)).

Definition decimalDouble (d : Decimal.uint) : Decimal.uint :=
  Decimal.rev (Decimal.Little.double (Decimal.rev d)).

Fixpoint decimalPow2Little (n : ℕ) : Decimal.uint :=
  match n with
  | zero => Decimal.D1 Decimal.Nil
  | succ k => Decimal.Little.double (decimalPow2Little k)
  end.

Definition decimalPow2 (n : ℕ) : Decimal.uint :=
  Decimal.rev (decimalPow2Little n).

Eval cbv in Corelib.Init.Number.UIntDecimal (decimalPow2 10).
Compute Corelib.Init.Number.UIntDecimal (decimalPow2 1092).
Check (123 : ℕ).
Compute (tail_add 12 30).
Eval cbv in decimalPow2 20.

Local Notation "'¬' A" := (A → 0%type) : type_scope.

Fixpoint nat_add n m :=
  match n with
  | zero => m
  | succ l => succ (l + m)
  end
where "n + m" := (nat_add n m) : nat_scope.

Definition NatLE (n m: ℕ) : Type := ∑ (l:ℕ), ((nat_add n l) = m).
Infix "≤" := NatLE : nat_scope.
Notation "n > m" := (¬ NatLE n m) : nat_scope.

Local Definition pred (n : ℕ) := match n with zero => zero | succ m => m end.
Local Definition succ_nonzero {n : ℕ} (p : succ n = zero) : 0 :=
  transport (fun k => match k with zero => 0%type | succ _ => 1%type end) p One.pt.
Local Definition le_succ {n m} (w : NatLE n m) : NatLE (succ n) (succ m) :=
  (w.1, ap succ w.2).
Local Definition le_pred {n m} (w : NatLE (succ n) (succ m)) : NatLE n m :=
  (w.1, ap pred w.2).

Fixpoint natLE (n : ℕ) : ∏ m, Sum.Sum (NatLE n m) (¬ NatLE n m).
Proof.
  refine '(match n with zero => _ | succ k => _ end).
  - intro m. exact (Sum.inl (m, refl m)).
  - intros [|m].
    + exact (Sum.inr (fun w => succ_nonzero w.2)).
    + elim (natLE k m) using Sum.Sum_rect.
      * intro w. exact (Sum.inl (le_succ w)).
      * intro h. exact (Sum.inr (fun w => h (le_pred w))).
Defined.

Definition NatLT (n m: ℕ) := ((succ n) ≤ m).
Infix "<" := NatLT : nat_scope.

Fixpoint natLT (n m:ℕ) : Type :=
  match n, m with
  | zero, succ _ => 1%type
  | zero, zero | succ _, zero => 0%type
  | succ n', succ m' => (natLT n' m')
  end.

Local Definition strict_or_equal (n m : ℕ) := Sum.Sum (NatLT n m) (n = m).
Declare Scope nat_comparison_scope.
Delimit Scope nat_comparison_scope with nat_compare.
Notation "n > m" := (NatLT m n) : nat_comparison_scope.
Notation "n ≤ m" := (strict_or_equal n m) : nat_comparison_scope.
Notation "n ≥ m" := (strict_or_equal m n) : nat_comparison_scope.

Local Definition compare_succ {n m} (w : strict_or_equal n m) : strict_or_equal (succ n) (succ m) :=
  match w with Sum.inl p => Sum.inl (le_succ p) | Sum.inr p => Sum.inr (ap succ p) end.
Local Definition compare_pred {n m} (w : strict_or_equal (succ n) (succ m)) : strict_or_equal n m :=
  match w with Sum.inl p => Sum.inl (le_pred p) | Sum.inr p => Sum.inr (ap pred p) end.

Local Definition absurd {X : Type} (z : 0) : X := match z with end.

Fixpoint not_le_iff_gt (n : ℕ) : ∏ m, (¬ strict_or_equal n m) ↔ NatLT m n.
Proof.
  refine '(match n with zero => _ | succ k => _ end).
  - intros [|m].
    + exact ((fun h => absurd (h (Sum.inr (refl zero)))),
             (fun w _ => succ_nonzero w.2)).
    + exact ((fun h => absurd (h (Sum.inl (m, refl _)))),
             (fun w _ => succ_nonzero w.2)).
  - intros [|m].
    + apply Sig.pair.
      * intro h. exists k. exact (refl (succ k)).
      * intros _ [w|p]. exact (succ_nonzero w.2). exact (succ_nonzero p).
    + pose (ih := not_le_iff_gt k m).
      exact ((fun h => le_succ (ih.1 (fun w => h (compare_succ w)))),
             (fun w v => ih.2 (le_pred w) (compare_pred v))).
Defined.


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

Local Definition of_Z (z : BinNums.Z) : Corelib.Init.Datatypes.option BinNums.N :=
  match z with
  | BinNums.Z0 => Corelib.Init.Datatypes.Some BinNums.N0
  | BinNums.Zpos p => Corelib.Init.Datatypes.Some (BinNums.Npos p)
  | BinNums.Zneg _ => Corelib.Init.Datatypes.None
  end.
Local Definition to_Z (n : BinNums.N) :=
  match n with BinNums.N0 => BinNums.Z0 | BinNums.Npos p => BinNums.Zpos p end.

Number Notation BinNat of_Z to_Z
  (via BinNums.N mapping [
       binZero => BinNums.N0, binPos => BinNums.Npos,
       binOne => BinNums.xH, binEven => BinNums.xO, binOdd => BinNums.xI
  ]) : binNat_scope.

Example binary_ten : (10%binNat) = binPos (binEven (binOdd (binEven binOne))) :=
  refl _.
