(** * Signed integers and arithmetic on their normal forms *)
From HoTTM Require Export Foundation.

Declare Scope integer_scope.
Delimit Scope integer_scope with Z.

Module Integer.
  (** The two signs carry the predecessor of the magnitude. A polynomial
      can therefore ask for a nonzero leading coefficient without storing
      a proof alongside every coefficient. *)
  Inductive Nonzero : Type :=
  | positive : ℕ → Nonzero
  | negative : ℕ → Nonzero.

  Inductive Integer : Type :=
  | zero : Integer
  | signed : Nonzero → Integer.

  Notation "'ℤ'" := Integer : type_scope.
  Bind Scope integer_scope with Integer.

  Definition of_nat (n : ℕ) : ℤ.
  Proof.
    destruct n as [|k].
    - exact zero.
    - exact (signed (positive k)).
  Defined.
  Coercion of_nat : Nat >-> Integer.

  Definition magnitude (x : ℤ) : ℕ.
  Proof.
    destruct x as [|[m|m]].
    - exact Nat.zero.
    - exact (Nat.succ m).
    - exact (Nat.succ m).
  Defined.

  Definition neg (x : ℤ) : ℤ.
  Proof.
    destruct x as [|[m|m]].
    - exact zero.
    - exact (signed (negative m)).
    - exact (signed (positive m)).
  Defined.

  (** Cancel a successor on each side until one magnitude is exhausted. *)
  (** @math [5.1.10] Turn a pair of naturals into a signed value. *)
  Fixpoint difference (m n : ℕ) {struct m} : ℤ.
  Proof.
    destruct m as [|m].
    - exact (neg (of_nat n)).
    - destruct n as [|n].
      + exact (signed (positive m)).
      + exact (difference m n).
  Defined.

  Definition add (x y : ℤ) : ℤ.
  Proof.
    destruct x as [|a].
    - exact y.
    - destruct y as [|b].
      + exact (signed a).
      + destruct a as [m|m], b as [n|n].
        * exact (signed (positive (Nat.add m (Nat.succ n)))).
        * exact (difference m n).
        * exact (difference n m).
        * exact (signed (negative (Nat.add m (Nat.succ n)))).
  Defined.

  Definition sub (x y : ℤ) : ℤ := add x (neg y).

  Definition mul (x y : ℤ) : ℤ.
  Proof.
    destruct x as [|a].
    - exact zero.
    - destruct y as [|b].
      + exact zero.
      + pose (p := of_nat (RocqNumberBridge.tail_mul
                          (magnitude (signed a)) (magnitude (signed b)))).
        destruct a, b.
        * exact p.
        * exact (neg p).
        * exact (neg p).
        * exact p.
  Defined.

  Definition one : ℤ := of_nat 1.
  Definition pow (x : ℤ) : ℕ → ℤ :=
    Nat.Nat_rect (λ _ ↦ ℤ) one (λ _ y ↦ mul x y).

  (** Use the bridge's unsigned digit folds for both signs. Negating zero
      gives the same zero, even with leading zeros or a hexadecimal input. *)
  Module Numerals.
    Import RocqNumberBridge (num_int(..), int(..), hexadecimal_int(..),
                             of_uint, of_hexadecimal_uint, to_uint).
    Definition read (d : num_int) : ℤ :=
      match d with
      | IntDecimal (dPos u) => of_nat (of_uint u)
      | IntDecimal (dNeg u) => neg (of_nat (of_uint u))
      | IntHexadecimal (xPos u) => of_nat (of_hexadecimal_uint u)
      | IntHexadecimal (xNeg u) => neg (of_nat (of_hexadecimal_uint u))
      end.

    Definition write (x : ℤ) : num_int :=
      IntDecimal
        (match x with
         | zero => dPos (to_uint Nat.zero)
         | signed (positive m) => dPos (to_uint (Nat.succ m))
         | signed (negative m) => dNeg (to_uint (Nat.succ m))
         end).
  End Numerals.

  Number Notation Integer Numerals.read Numerals.write : integer_scope.
  Infix "+" := add : integer_scope.
  Infix "-" := sub : integer_scope.
  Notation "- x" := (neg x) : integer_scope.
  Infix "*" := mul : integer_scope.
  Notation "x ^ n" := (pow x n%_nat) : integer_scope.
  Local Open Scope integer_scope.

  Theorem magnitude_of_nat (n : ℕ) : magnitude (of_nat n) = n.
  Proof. destruct n. exact (refl _). exact (refl _). Defined.

  Definition of_nat_injective (m n : ℕ) (e : of_nat m = of_nat n) : m = n :=
    ((magnitude_of_nat m)⁻¹ · ap magnitude e · magnitude_of_nat n)%_eq.

  Theorem of_nat_add (m n : ℕ) : of_nat (m + n)%nat = (m + n)%Z.
  Proof.
    destruct m as [|m].
    - exact (refl _).
    - destruct n as [|n].
      + apply (ap (λ k ↦ signed (positive k))).
        elim m.
        * exact (refl _).
        * intros k ih. exact (ap Nat.succ ih).
      + exact (refl _).
  Defined.

  Theorem of_nat_mul (m n : ℕ) :
    of_nat (RocqNumberBridge.tail_mul m n) = (m * n)%Z.
  Proof.
    destruct m as [|m].
    - exact (refl _).
    - destruct n as [|n].
      + change (of_nat (RocqNumberBridge.tail_mul m 0) = zero).
        elim m.
        * exact (refl _).
        * intros k ih. exact ih.
      + exact (refl _).
  Defined.

  Theorem add_zero (x : ℤ) : x + 0 = x.
  Proof. destruct x. exact (refl _). exact (refl _). Defined.

  Theorem mul_zero (x : ℤ) : x * 0 = 0.
  Proof. destruct x. exact (refl _). exact (refl _). Defined.

  Theorem difference_self (n : ℕ) : difference n n = 0.
  Proof. elim n. exact (refl _). intros k ih. exact ih. Defined.

  Theorem sub_self (x : ℤ) : x - x = 0.
  Proof.
    destruct x as [|[m|m]].
    - exact (refl _).
    - exact (difference_self m).
    - exact (difference_self m).
  Defined.
  Derive Branches Nonzero.
  Derive Branches Integer.
End Integer.

Export (notations, coercions) Integer.
