Require Export HoTTM.Foundation.Set.
Import BasicTypes.Nat.

Local Open Scope nat_scope.


Section DecimalArithmetic.
  Import RocqNumberBridge DecimalDigits.

  Definition decimal_succ (d : uint) : uint := reverse_digits (successor (reverse_digits d)).
  Definition decimal_double (d : uint) : uint := reverse_digits (double (reverse_digits d)).

  Fixpoint decimal_pow2_little_endian (n : ℕ) : uint :=
    match n with
    | zero => D1 DNil
    | succ k => double (decimal_pow2_little_endian k)
    end.
  Definition decimal_pow2 (n : ℕ) : uint := reverse_digits (decimal_pow2_little_endian n).
End DecimalArithmetic.

Eval cbv in RocqNumberBridge.UIntDecimal (decimal_pow2 10).
Compute RocqNumberBridge.UIntDecimal (decimal_pow2 1092).
Check (123 : ℕ).
Compute (RocqNumberBridge.tail_add 12 30).
Eval cbv in decimal_pow2 20.

Notation nat_add := Nat.add.
Infix "+" := Nat.add : nat_scope.

Definition nat_le (n m: ℕ) : Type := ∑ (l:ℕ), ((nat_add n l) = m).
Infix "≤" := nat_le : nat_scope.
Notation "n > m" := (nat_le n m → 0%type) : nat_scope.

Local Definition pred (n : ℕ) := match n with zero => zero | succ m => m end.
Local Definition succ_nonzero {n : ℕ} (p : succ n = zero) : 0 :=
  transport (fun k => match k with zero => 0%type | succ _ => 1%type end) p One.pt.
Local Definition le_succ {n m} (w : nat_le n m) : nat_le (succ n) (succ m) :=
  (w.1, ap succ w.2).
Local Definition le_pred {n m} (w : nat_le (succ n) (succ m)) : nat_le n m :=
  (w.1, ap pred w.2).

Fixpoint decide_nat_le (n : ℕ) : ∏ m, Sum.Sum (nat_le n m) (nat_le n m → 0%type).
Proof.
  refine '(match n with zero => _ | succ k => _ end).
  - intro m. exact (Sum.inl (m, refl m)).
  - intros [|m].
    + exact (Sum.inr (fun w => succ_nonzero w.2)).
    + elim (decide_nat_le k m) using Sum.Sum_rect.
      * intro w. exact (Sum.inl (le_succ w)).
      * intro h. exact (Sum.inr (fun w => h (le_pred w))).
Defined.

Definition nat_lt (n m: ℕ) := ((succ n) ≤ m).
Infix "<" := nat_lt : nat_scope.

Fixpoint nat_lt_recursive (n m:ℕ) : Type :=
  match n, m with
  | zero, succ _ => 1%type
  | zero, zero | succ _, zero => 0%type
  | succ n', succ m' => (nat_lt_recursive n' m')
  end.

Local Definition strict_or_equal (n m : ℕ) := Sum.Sum (nat_lt n m) (n = m).
Declare Scope nat_comparison_scope.
Delimit Scope nat_comparison_scope with nat_compare.
Notation "n > m" := (nat_lt m n) : nat_comparison_scope.
Notation "n ≤ m" := (strict_or_equal n m) : nat_comparison_scope.
Notation "n ≥ m" := (strict_or_equal m n) : nat_comparison_scope.

Local Definition compare_succ {n m} (w : strict_or_equal n m) : strict_or_equal (succ n) (succ m) :=
  match w with Sum.inl p => Sum.inl (le_succ p) | Sum.inr p => Sum.inr (ap succ p) end.
Local Definition compare_pred {n m} (w : strict_or_equal (succ n) (succ m)) : strict_or_equal n m :=
  match w with Sum.inl p => Sum.inl (le_pred p) | Sum.inr p => Sum.inr (ap pred p) end.

Local Definition absurd {X : Type} (z : 0) : X := match z with end.

Fixpoint not_le_iff_gt (n : ℕ) : ∏ m, (strict_or_equal n m → 0%type) ↔ nat_lt m n.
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


Example binary_ten : (10%binNat) = binPos (binEven (binOdd (binEven binOne))) :=
  refl _.
