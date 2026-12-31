(** Rocq reads a numeral as a decimal or hexadecimal digit representation.
    The registrations below give its parser the digit constructors under [-noinit].
    [Number Notation] supplies the conversions between those representations and
    HoTTM’s unary and binary naturals. The scope selects the output format.
    These readers and printers precede equality and univalence. *)
(************************************************************************)
(* Portions derived from The Rocq Prover.                               *)
(* Copyright INRIA, CNRS and contributors.                              *)
(* See the upstream version history and CREDITS for authors and dates.  *)
(*                                                                      *)
(* HoTTM modifications, 2026-12-09 through 2026-12-13.                      *)
(* Adapted numeral registrations and conversions for HoTTM's Nat and    *)
(* integrated decimal and hexadecimal digit operations.                 *)
(*                                                                      *)
(* Distributed under the GNU Lesser General Public License Version 2.1. *)
(* See LICENSE for the full license text.                               *)
(*                                                                      *)
(* Upstream: https://github.com/rocq-prover/rocq                        *)
(************************************************************************)

From HoTTM.Foundation Require Export BasicTypes.

(** The signed digit readers return [Some n] or [None] under [-noinit]. *)
Inductive option (A:Type) : Type :=
  | Some : A → option A
  | None : option A.

Arguments Some {A} a.
Arguments None {A}.

Import BasicTypes.Nat.
Local Notation O := zero.
Local Notation S := succ.

Declare ML Module "rocq-runtime.plugins.number_string_notation".

(** ** Tail-recursive versions of [add] and [mul] *)

Fixpoint tail_add n m :=
  match n with
    | O => m
    | S n => tail_add n (S m)
  end.

(** [tail_addmul r n m] is [r + n * m]. *)

Fixpoint tail_addmul r n m :=
  match n with
    | O => r
    | S n => tail_addmul (tail_add m r) n m
  end.

Definition tail_mul n m := tail_addmul O n m.

(****************)
(* Number Types *)
(****************)

(*
  uint             -     Decimal   Unsigned Integers
  hexadecimal_uint - Hexadecimal   Unsigned Integers
  num_uint         -        uint + hexadecimal_uint

  int              -     Decimal     Signed Integers
  hexadecimal_int  - Hexadecimal     Signed Integers
  num_int          -         int + hexadecimal_int

  decimal          -     Decimal            Numbers
  hexadecimal      - Hexadecimal            Numbers
  number           -     decimal + hexadecimal
*)


(* unsigned integers *)
Inductive uint : Type :=
| DNil: uint  (* the number terminator *)
| D0 : uint → uint | D1 : uint → uint | D2 : uint → uint | D3 : uint → uint
| D4 : uint → uint | D5 : uint → uint | D6 : uint → uint | D7 : uint → uint
| D8 : uint → uint | D9 : uint → uint.

Declare Scope uint_scope.
Delimit Scope uint_scope with uint.
Bind Scope uint_scope with uint.
Register uint as num.uint.type.

Inductive hexadecimal_uint : Type :=
| xNil: hexadecimal_uint  (* the number terminator *)
| x0 : hexadecimal_uint → hexadecimal_uint | x1 : hexadecimal_uint → hexadecimal_uint
| x2 : hexadecimal_uint → hexadecimal_uint | x3 : hexadecimal_uint → hexadecimal_uint
| x4 : hexadecimal_uint → hexadecimal_uint | x5 : hexadecimal_uint → hexadecimal_uint
| x6 : hexadecimal_uint → hexadecimal_uint | x7 : hexadecimal_uint → hexadecimal_uint
| x8 : hexadecimal_uint → hexadecimal_uint | x9 : hexadecimal_uint → hexadecimal_uint
| xa : hexadecimal_uint → hexadecimal_uint | xb : hexadecimal_uint → hexadecimal_uint
| xc : hexadecimal_uint → hexadecimal_uint | xd : hexadecimal_uint → hexadecimal_uint
| xe : hexadecimal_uint → hexadecimal_uint | xf : hexadecimal_uint → hexadecimal_uint.

Declare Scope hexadecimal_uint_scope.
Delimit Scope hexadecimal_uint_scope with hexadecimal_uint.
Bind Scope hexadecimal_uint_scope with hexadecimal_uint.
Register hexadecimal_uint as num.hexadecimal_uint.type.

(* signed integers *)
Inductive int : Type :=
  | dPos : uint → int
  | dNeg : uint → int.

Declare Scope int_scope.
Delimit Scope int_scope with int.
Bind Scope int_scope with int.
Register int as num.int.type.

Inductive hexadecimal_int : Type :=
  | xPos : hexadecimal_uint → hexadecimal_int
  | xNeg : hexadecimal_uint → hexadecimal_int.

Declare Scope hexadecimal_int_scope.
Delimit Scope hexadecimal_int_scope with hexadecimal_int.
Bind Scope hexadecimal_int_scope with hexadecimal_int.
Register hexadecimal_int as num.hexadecimal_int.type.

Inductive decimal : Type :=
 | Dec   : int → uint       → decimal
 | DecExp: int → uint → int → decimal.

Register decimal as num.decimal.type.

Inductive hexadecimal : Type :=
 | Hex   : hexadecimal_int → hexadecimal_uint       → hexadecimal
 | HexExp: hexadecimal_int → hexadecimal_uint → int → hexadecimal.

Register hexadecimal as num.hexadecimal.type.

Inductive num_uint : Type :=
  |     UIntDecimal: uint → num_uint
  | UIntHexadecimal: hexadecimal_uint → num_uint.

Register num_uint   as num.num_uint.type.

Inductive num_int : Type :=
  | IntDecimal    : int → num_int
  | IntHexadecimal: hexadecimal_int → num_int.

Register num_int    as num.num_int.type.

Inductive number : Type :=
  |     Decimal: decimal → number
  | Hexadecimal: hexadecimal → number.

Register number as num.number.type.

(** * Operations on decimal digits *)
Module DecimalDigits.
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Numerals/Decimal.v.
    Digit algorithms adapted from Rocq via Coq-HoTT. Copyright INRIA, CNRS and contributors.
    The Coq Development Team. Modified for Coq-HoTT. HoTTM adaptation dated 2026-12-09.
    GNU Lesser General Public License version 2.1. See docs/licenses/Rocq-LGPL-2.1.txt. *)

Fixpoint digit_count d :=
  match d with
  | DNil => Nat.zero
  | D0 d | D1 d | D2 d | D3 d | D4 d | D5 d | D6 d | D7 d | D8 d | D9 d =>
    Nat.succ (digit_count d)
  end.

Fixpoint trim_leading_zeros d :=
  match d with
  | D0 d => trim_leading_zeros d
  | _ => d
  end.

Definition normalize_unsigned d :=
  match trim_leading_zeros d with
  | DNil => (D0 DNil)
  | d => d
  end.

Definition normalize_signed d :=
  match d with
  | dPos d => dPos (normalize_unsigned d)
  | dNeg d =>
    match trim_leading_zeros d with
    | DNil => dPos (D0 DNil)
    | d => dNeg d
    end
  end.

Definition negate (d:int) :=
  match d with
  | dPos d => dNeg d
  | dNeg d => dPos d
  end.

Fixpoint reverse_append (d d' : uint) :=
  match d with
  | DNil => d'
  | D0 d => reverse_append d (D0 d')
  | D1 d => reverse_append d (D1 d')
  | D2 d => reverse_append d (D2 d')
  | D3 d => reverse_append d (D3 d')
  | D4 d => reverse_append d (D4 d')
  | D5 d => reverse_append d (D5 d')
  | D6 d => reverse_append d (D6 d')
  | D7 d => reverse_append d (D7 d')
  | D8 d => reverse_append d (D8 d')
  | D9 d => reverse_append d (D9 d')
  end.

Definition reverse_digits d := reverse_append d DNil.

Definition append_digits d d' := reverse_append (reverse_digits d) d'.

Definition append_signed d1 d2 :=
  match d1 with dPos d1 => dPos (append_digits d1 d2) | dNeg d1 => dNeg (append_digits d1 d2) end.

Definition strip_trailing_zeros d : uint × ℕ :=
  let fix aux (d_rev : uint) : uint × ℕ :=
    match d_rev with
    | D0 d_rev => let (r, n) := aux d_rev in Sig.pair r (Nat.succ n)
    | _ => Sig.pair d_rev Nat.zero
    end in
  let (r, n) := aux (reverse_digits d) in Sig.pair (reverse_digits r) n.

Definition strip_signed_trailing_zeros d : int × ℕ :=
  match d with
  | dPos d => let (r, n) := strip_trailing_zeros d in Sig.pair (dPos r) n
  | dNeg d => let (r, n) := strip_trailing_zeros d in Sig.pair (dNeg r) n
  end.

Fixpoint successor (d:uint) :=
  match d with
  | DNil => D1 DNil
  | D0 d => D1 d | D1 d => D2 d
  | D2 d => D3 d | D3 d => D4 d
  | D4 d => D5 d | D5 d => D6 d
  | D6 d => D7 d | D7 d => D8 d
  | D8 d => D9 d | D9 d => D0 (successor d)
  end.

Fixpoint double d :=
  match d with
  | DNil => DNil
  | D0 d => D0 (double d)
  | D1 d => D2 (double d)
  | D2 d => D4 (double d)
  | D3 d => D6 (double d)
  | D4 d => D8 (double d)
  | D5 d => D0 (double_succ d)
  | D6 d => D2 (double_succ d)
  | D7 d => D4 (double_succ d)
  | D8 d => D6 (double_succ d)
  | D9 d => D8 (double_succ d)
  end

with double_succ d :=
  match d with
  | DNil => D1 DNil
  | D0 d => D1 (double d)
  | D1 d => D3 (double d)
  | D2 d => D5 (double d)
  | D3 d => D7 (double d)
  | D4 d => D9 (double d)
  | D5 d => D1 (double_succ d)
  | D6 d => D3 (double_succ d)
  | D7 d => D5 (double_succ d)
  | D8 d => D7 (double_succ d)
  | D9 d => D9 (double_succ d)
  end.
End DecimalDigits.

(** * Operations on hexadecimal digits *)
Module HexadecimalDigits.
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Numerals/Hexadecimal.v.
    Digit algorithms adapted from Rocq via Coq-HoTT. Copyright INRIA, CNRS and contributors.
    The Coq Development Team. Modified for Coq-HoTT. HoTTM adaptation dated 2026-12-09.
    GNU Lesser General Public License version 2.1. See docs/licenses/Rocq-LGPL-2.1.txt. *)

Fixpoint digit_count d :=
  match d with
  | xNil => Nat.zero
  | x0 d | x1 d | x2 d | x3 d | x4 d | x5 d | x6 d | x7 d | x8 d | x9 d
  | xa d | xb d | xc d | xd d | xe d | xf d =>
    Nat.succ (digit_count d)
  end.

Fixpoint trim_leading_zeros d :=
  match d with
  | x0 d => trim_leading_zeros d
  | _ => d
  end.

Definition normalize_unsigned d :=
  match trim_leading_zeros d with
  | xNil => (x0 xNil)
  | d => d
  end.

Definition normalize_signed d :=
  match d with
  | xPos d => xPos (normalize_unsigned d)
  | xNeg d =>
    match trim_leading_zeros d with
    | xNil => xPos (x0 xNil)
    | d => xNeg d
    end
  end.

Definition negate (d:hexadecimal_int) :=
  match d with
  | xPos d => xNeg d
  | xNeg d => xPos d
  end.

Fixpoint reverse_append (d d' : hexadecimal_uint) :=
  match d with
  | xNil => d'
  | x0 d => reverse_append d (x0 d')
  | x1 d => reverse_append d (x1 d')
  | x2 d => reverse_append d (x2 d')
  | x3 d => reverse_append d (x3 d')
  | x4 d => reverse_append d (x4 d')
  | x5 d => reverse_append d (x5 d')
  | x6 d => reverse_append d (x6 d')
  | x7 d => reverse_append d (x7 d')
  | x8 d => reverse_append d (x8 d')
  | x9 d => reverse_append d (x9 d')
  | xa d => reverse_append d (xa d')
  | xb d => reverse_append d (xb d')
  | xc d => reverse_append d (xc d')
  | xd d => reverse_append d (xd d')
  | xe d => reverse_append d (xe d')
  | xf d => reverse_append d (xf d')
  end.

Definition reverse_digits d := reverse_append d xNil.

Definition append_digits d d' := reverse_append (reverse_digits d) d'.

Definition append_signed d1 d2 :=
  match d1 with xPos d1 => xPos (append_digits d1 d2) | xNeg d1 => xNeg (append_digits d1 d2) end.

Definition strip_trailing_zeros d : hexadecimal_uint × ℕ :=
  let fix aux (d_rev : hexadecimal_uint) : hexadecimal_uint × ℕ :=
    match d_rev with
    | x0 d_rev => let (r, n) := aux d_rev in Sig.pair r (Nat.succ n)
    | _ => Sig.pair d_rev Nat.zero
    end in
  let (r, n) := aux (reverse_digits d) in Sig.pair (reverse_digits r) n.

Definition strip_signed_trailing_zeros d : hexadecimal_int × ℕ :=
  match d with
  | xPos d => let (r, n) := strip_trailing_zeros d in Sig.pair (xPos r) n
  | xNeg d => let (r, n) := strip_trailing_zeros d in Sig.pair (xNeg r) n
  end.

Fixpoint double d :=
  match d with
  | xNil => xNil
  | x0 d => x0 (double d)
  | x1 d => x2 (double d)
  | x2 d => x4 (double d)
  | x3 d => x6 (double d)
  | x4 d => x8 (double d)
  | x5 d => xa (double d)
  | x6 d => xc (double d)
  | x7 d => xe (double d)
  | x8 d => x0 (double_succ d)
  | x9 d => x2 (double_succ d)
  | xa d => x4 (double_succ d)
  | xb d => x6 (double_succ d)
  | xc d => x8 (double_succ d)
  | xd d => xa (double_succ d)
  | xe d => xc (double_succ d)
  | xf d => xe (double_succ d)
  end

with double_succ d :=
  match d with
  | xNil => x1 xNil
  | x0 d => x1 (double d)
  | x1 d => x3 (double d)
  | x2 d => x5 (double d)
  | x3 d => x7 (double d)
  | x4 d => x9 (double d)
  | x5 d => xb (double d)
  | x6 d => xd (double d)
  | x7 d => xf (double d)
  | x8 d => x1 (double_succ d)
  | x9 d => x3 (double_succ d)
  | xa d => x5 (double_succ d)
  | xb d => x7 (double_succ d)
  | xc d => x9 (double_succ d)
  | xd d => xb (double_succ d)
  | xe d => xd (double_succ d)
  | xf d => xf (double_succ d)
  end.
End HexadecimalDigits.

(***************)
(* Conversions *)
(***************)

(* `uint ↔ ℕ`

  of_uint:                        uint → ℕ
  to_uint_little:                    ℕ → uint → uint
  to_uint:                           ℕ → uint

  of_hexadecimal_uint:hexadecimal_uint → ℕ
  to_hexadecimal_uint_little:        ℕ → hexadecimal_uint → hexadecimal_uint
  to_hexadecimal_uint:               ℕ → hexadecimal_uint

  of_num_uint:                num_uint → ℕ
  to_num_dec_uint:                   ℕ → num_uint
  to_num_hex_uint:                   ℕ → num_uint

   `ℕ → int → (option ℕ)`

  of_int:                          int → option ℕ
  to_int:                            ℕ → int

  of_hexadecimal_int:  hexadecimal_int → option ℕ
  to_hexadecimal_int:                ℕ → hexadecimal_int

  of_num_int:                  num_int → option ℕ
  to_num_int:                        ℕ → num_int
*)

Fixpoint fold_uint {A : Type} (shift next : A → A) (acc : A) (d : uint) : A :=
  match d with
  | DNil => acc
  | D0 rest => fold_uint shift next (shift acc) rest
  | D1 rest => fold_uint shift next (next (shift acc)) rest
  | D2 rest => fold_uint shift next (next (next (shift acc))) rest
  | D3 rest => fold_uint shift next (next (next (next (shift acc)))) rest
  | D4 rest => fold_uint shift next (next (next (next (next (shift acc))))) rest
  | D5 rest => fold_uint shift next (next (next (next (next (next (shift acc)))))) rest
  | D6 rest => fold_uint shift next (next (next (next (next (next (next (shift acc))))))) rest
  | D7 rest => fold_uint shift next (next (next (next (next (next (next (next (shift acc)))))))) rest
  | D8 rest => fold_uint shift next (next (next (next (next (next (next (next (next (shift acc))))))))) rest
  | D9 rest => fold_uint shift next (next (next (next (next (next (next (next (next (next (shift acc)))))))))) rest
  end.

Definition of_uint (d : uint) : ℕ :=
  let ten := S (S (S (S (S (S (S (S (S (S (O)))))))))) in
  fold_uint (tail_mul ten) S O d.

Fixpoint to_uint_little (n:ℕ) (acc:uint) :=
  match n with
  | O => acc
  | S n => to_uint_little n (DecimalDigits.successor acc)
  end.

Definition to_uint (n:ℕ) : uint :=
  DecimalDigits.reverse_digits (to_uint_little n (D0 DNil)).

Fixpoint fold_hexadecimal_uint {A : Type} (shift next : A → A) (acc : A) (d : hexadecimal_uint) : A :=
  match d with
  | xNil => acc
  | x0 rest => fold_hexadecimal_uint shift next (shift acc) rest
  | x1 rest => fold_hexadecimal_uint shift next (next (shift acc)) rest
  | x2 rest => fold_hexadecimal_uint shift next (next (next (shift acc))) rest
  | x3 rest => fold_hexadecimal_uint shift next (next (next (next (shift acc)))) rest
  | x4 rest => fold_hexadecimal_uint shift next (next (next (next (next (shift acc))))) rest
  | x5 rest => fold_hexadecimal_uint shift next (next (next (next (next (next (shift acc)))))) rest
  | x6 rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (shift acc))))))) rest
  | x7 rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (shift acc)))))))) rest
  | x8 rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (shift acc))))))))) rest
  | x9 rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (shift acc)))))))))) rest
  | xa rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (shift acc))))))))))) rest
  | xb rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (next (shift acc)))))))))))) rest
  | xc rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (next (next (shift acc))))))))))))) rest
  | xd rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (next (next (next (shift acc)))))))))))))) rest
  | xe rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (next (next (next (next (shift acc))))))))))))))) rest
  | xf rest => fold_hexadecimal_uint shift next (next (next (next (next (next (next (next (next (next (next (next (next (next (next (next (shift acc)))))))))))))))) rest
  end.

Definition of_hexadecimal_uint (d : hexadecimal_uint) : ℕ :=
  let sixteen := S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (O)))))))))))))))) in
  fold_hexadecimal_uint (tail_mul sixteen) S O d.

Fixpoint to_hexadecimal_uint_little (n:ℕ) (acc:hexadecimal_uint): hexadecimal_uint :=
  let fix succ (d:hexadecimal_uint): hexadecimal_uint :=
    match d with
    | xNil => x1 xNil
    | x0 d => x1 d | x1 d => x2 d | x2 d => x3 d | x3 d => x4 d
    | x4 d => x5 d | x5 d => x6 d | x6 d => x7 d | x7 d => x8 d
    | x8 d => x9 d | x9 d => xa d | xa d => xb d | xb d => xc d
    | xc d => xd d | xd d => xe d | xe d => xf d | xf d => x0 (succ d)
    end in
  match n with
  | O => acc
  | S n => to_hexadecimal_uint_little n (succ acc)
  end.

Definition to_hexadecimal_uint (n:ℕ) :=
  HexadecimalDigits.reverse_digits (to_hexadecimal_uint_little n (x0 xNil)).

Definition of_num_uint (d:num_uint) :=
  match d with
  | UIntDecimal     d => of_uint d
  | UIntHexadecimal d => of_hexadecimal_uint d
  end.

Definition to_num_dec_uint (n:ℕ) :=
  (UIntDecimal (to_uint n)).

Definition to_num_hex_uint (n:ℕ) :=
  (UIntHexadecimal (to_hexadecimal_uint n)).

(* The signed readers take positive and negative digit strings at the same
   universe. Keep this public instance while using the general normalizers. *)
Definition of_int@{u +} (d:int@{u u}): (option ℕ) :=
  match DecimalDigits.normalize_signed d with
  | dPos u => Some (of_uint u)
  | _ => None
  end.

Definition to_int n := dPos (to_uint n).

Definition of_hexadecimal_int@{u +} (d:hexadecimal_int@{u u}): (option ℕ) :=
  match HexadecimalDigits.normalize_signed d with
  | xPos u => Some (of_hexadecimal_uint u)
  | _ => None
  end.

Definition to_hexadecimal_int n := xPos (to_hexadecimal_uint n).

Definition of_num_int (d:num_int) : (option ℕ) :=
  match d with
  | IntDecimal d => of_int d
  | IntHexadecimal d => of_hexadecimal_int d
  end.

Definition to_num_int n := IntDecimal (to_int n).

(********************************)
(* Number Notation Declarations *)
(********************************)

Definition num_uint_of_num_uint (i : num_uint) := i.
Number Notation num_uint    num_uint_of_num_uint     num_uint_of_num_uint
  : uint_scope.

Definition num_int_of_num_int   (i : num_int)  := i.
Number Notation num_int     num_int_of_num_int        num_int_of_num_int
  : int_scope.

Number Notation Nat    of_num_uint           to_num_dec_uint
  (abstract after 5000) : nat_scope.

Declare Scope hex_nat_scope.
Delimit Scope hex_nat_scope with hexnat.

Number Notation Nat    of_num_uint            to_num_hex_uint
  (abstract after 5000) : hex_nat_scope.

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

(* Rocq can read a total conversion on HoTTM's registered unsigned digit
   strings. Decimal and hexadecimal input both accumulate directly in binary. *)
Module BinaryDigits.
  Fixpoint positive_succ (p : BinPositive) : BinPositive :=
    match p with
    | binOne => binEven binOne
    | binEven q => binOdd q
    | binOdd q => binEven (positive_succ q)
    end.

  Fixpoint positive_add (p q : BinPositive) : BinPositive :=
    match p, q with
    | binOne, _ => positive_succ q
    | _, binOne => positive_succ p
    | binEven x, binEven y => binEven (positive_add x y)
    | binEven x, binOdd y | binOdd x, binEven y => binOdd (positive_add x y)
    | binOdd x, binOdd y => binEven (positive_succ (positive_add x y))
    end.

  Definition successor (n : BinNat) : BinNat :=
    match n with binZero => binPos binOne | binPos p => binPos (positive_succ p) end.

  Definition times_ten (n : BinNat) : BinNat :=
    match n with
    | binZero => binZero
    | binPos p => binPos (binEven (positive_add p (binEven (binEven p))))
    end.

  Definition times_sixteen (n : BinNat) : BinNat :=
    match n with
    | binZero => binZero
    | binPos p => binPos (binEven (binEven (binEven (binEven p))))
    end.

  Definition read (d : num_uint) : BinNat :=
    match d with
    | UIntDecimal ds => fold_uint times_ten successor binZero ds
    | UIntHexadecimal ds => fold_hexadecimal_uint times_sixteen successor binZero ds
    end.

  Fixpoint little_decimal (p : BinPositive) : uint :=
    match p with
    | binOne => D1 DNil
    | binEven q => DecimalDigits.double (little_decimal q)
    | binOdd q => DecimalDigits.double_succ (little_decimal q)
    end.

  Definition write (n : BinNat) : num_uint :=
    UIntDecimal (match n with
                 | binZero => D0 DNil
                 | binPos p => DecimalDigits.reverse_digits (little_decimal p)
                 end).
End BinaryDigits.

Number Notation BinNat BinaryDigits.read BinaryDigits.write : binNat_scope.

(* Arguments of_uint             d%_uint_scope. *)
(* Definition num_uint_of_num_uint (i:num_uint) := i. *)
(* Number Notation num_uint num_uint_of_num_uint num_uint_of_num_uint : uint_scope. *)
(* Definition uint_of_uint (i:uint) := i. *)
(* Number Notation uint uint_of_uint uint_of_uint : uint_scope. *)

(* Arguments of_hexadecimal_uint d%_hexadecimal_uint_scope. *)
(* Definition hexadecimal_uint_of_hexadecimal_uint (i:hexadecimal_uint) := i. *)
(* Number Notation hexadecimal_uint hexadecimal_uint_of_hexadecimal_uint hexadecimal_uint_of_hexadecimal_uint : hexadecimal_uint_scope. *)
(* Arguments of_int              d%_int_scope. *)
(* Definition num_int_of_num_int (i:num_int) := i. *)
(* Number Notation num_int num_int_of_num_int num_int_of_num_int : int_scope. *)

(* Definition  int_of_int  (i:int)  := i. *)
(* Number Notation int   int_of_int   int_of_int  : int_scope. *)

(* Arguments of_hex_int          d%_hexadecimal_int_scope. *)
(* Definition  hexadecimal_int_of_hexadecimal_int  (i:hexadecimal_int)  := i. *)
(* Number Notation hexadecimal_int   hexadecimal_int_of_hexadecimal_int   hexadecimal_int_of_hexadecimal_int  : hexadecimal_int_scope. *)

(* Number Notation Nat of_num_uint to_num_uint (abstract after 5000) : nat_scope. *)

(* Number Notation Nat of_num_uint to_num_hex_uint (abstract after 5000) : hexadecimal_int_scope. *)

Derive Branches option.
Derive Branches uint.
Derive Branches hexadecimal_uint.
Derive Branches int.
Derive Branches hexadecimal_int.
Derive Branches decimal.
Derive Branches hexadecimal.
Derive Branches num_uint.
Derive Branches num_int.
Derive Branches number.
Derive Branches BinPositive.
Derive Branches BinNat.
