(************************************************************************)
(* Portions derived from The Rocq Prover.                               *)
(* Copyright INRIA, CNRS and contributors.                              *)
(* See the upstream version history and CREDITS for authors and dates.  *)
(*                                                                      *)
(* Adapted and consolidated for HoTTM in Infra/Number.v:                *)
(* numeral representations, registrations, and conversions for HoTTM's  *)
(* NaturalNumber type.                                                  *)
(*                                                                      *)
(* Distributed under the GNU Lesser General Public License Version 2.1. *)
(* See LICENSE for the full license text.                               *)
(*                                                                      *)
(* Upstream: https://github.com/rocq-prover/rocq                        *)
(************************************************************************)

Require Import HoTTM.Equivalence HoTTM.Infra.Datatypes.

(* `ITT.v` defines `NaturalNumber` (ℕ) with `zero` and `succ` constructors *)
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
Inductive uint :=
| DNil: uint  (* the number terminator *)
| D0 (_:uint) | D1 (_:uint) | D2 (_:uint) | D3 (_:uint)
| D4 (_:uint) | D5 (_:uint) | D6 (_:uint) | D7 (_:uint)
| D8 (_:uint) | D9 (_:uint).

Declare Scope uint_scope.
Delimit Scope uint_scope with uint.
Bind Scope uint_scope with uint.
Register uint as num.uint.type.

Inductive hexadecimal_uint :=
| xNil: hexadecimal_uint  (* the number terminator *)
| x0 (_:hexadecimal_uint) | x1 (_:hexadecimal_uint)
| x2 (_:hexadecimal_uint) | x3 (_:hexadecimal_uint)
| x4 (_:hexadecimal_uint) | x5 (_:hexadecimal_uint)
| x6 (_:hexadecimal_uint) | x7 (_:hexadecimal_uint)
| x8 (_:hexadecimal_uint) | x9 (_:hexadecimal_uint)
| xa (_:hexadecimal_uint) | xb (_:hexadecimal_uint)
| xc (_:hexadecimal_uint) | xd (_:hexadecimal_uint)
| xe (_:hexadecimal_uint) | xf (_:hexadecimal_uint).

Declare Scope hexadecimal_uint_scope.
Delimit Scope hexadecimal_uint_scope with hexadecimal_uint.
Bind Scope hexadecimal_uint_scope with hexadecimal_uint.
Register hexadecimal_uint as num.hexadecimal_uint.type.

(* signed integers *)
Variant int :=
  | dPos : uint → int
  | dNeg : uint → int.

Declare Scope int_scope.
Delimit Scope int_scope with int.
Bind Scope int_scope with int.
Register int as num.int.type.

Variant hexadecimal_int :=
  | xPos : hexadecimal_uint → hexadecimal_int
  | xNeg : hexadecimal_uint → hexadecimal_int.

Declare Scope hexadecimal_int_scope.
Delimit Scope hexadecimal_int_scope with hexadecimal_int.
Bind Scope hexadecimal_int_scope with hexadecimal_int.
Register hexadecimal_int as num.hexadecimal_int.type.

Variant decimal :=
 | Dec   : int → uint       → decimal
 | DecExp: int → uint → int → decimal.

Register decimal as num.decimal.type.

Variant hexadecimal :=
 | Hex   : hexadecimal_int → hexadecimal_uint       → hexadecimal
 | HexExp: hexadecimal_int → hexadecimal_uint → int → hexadecimal.

Register hexadecimal as num.hexadecimal.type.

Variant num_uint :=
  |     UIntDecimal: uint → num_uint
  | UIntHexadecimal: hexadecimal_uint → num_uint.

Register num_uint   as num.num_uint.type.

Variant num_int :=
  | IntDecimal    : int → num_int
  | IntHexadecimal: hexadecimal_int → num_int.

Register num_int    as num.num_int.type.

Variant number :=
  |     Decimal: decimal → number
  | Hexadecimal: hexadecimal → number.

Register number as num.number.type.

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

Definition of_uint (d:uint) :=
  let fix of_uint_acc (d:uint)(acc:ℕ) :=
    let ten := (S (S (S (S (S (S (S (S (S (S O)))))))))) in
    match d with
    | DNil => acc
    | D0 d => of_uint_acc d (tail_mul ten acc)
    | D1 d => of_uint_acc d (S (tail_mul ten acc))
    | D2 d => of_uint_acc d (S (S (tail_mul ten acc)))
    | D3 d => of_uint_acc d (S (S (S (tail_mul ten acc))))
    | D4 d => of_uint_acc d (S (S (S (S (tail_mul ten acc)))))
    | D5 d => of_uint_acc d (S (S (S (S (S (tail_mul ten acc))))))
    | D6 d => of_uint_acc d (S (S (S (S (S (S (tail_mul ten acc)))))))
    | D7 d => of_uint_acc d (S (S (S (S (S (S (S (tail_mul ten acc))))))))
    | D8 d => of_uint_acc d (S (S (S (S (S (S (S (S (tail_mul ten acc)))))))))
    | D9 d => of_uint_acc d (S (S (S (S (S (S (S (S (S (tail_mul ten acc))))))))))
    end in
  (of_uint_acc d O).

Fixpoint to_uint_little (n:ℕ) (acc:uint) :=
  let fix succ (d:uint) :=
    match d with
    | DNil => D1 DNil
    | D0 d => D1 d | D1 d => D2 d
    | D2 d => D3 d | D3 d => D4 d
    | D4 d => D5 d | D5 d => D6 d
    | D6 d => D7 d | D7 d => D8 d
    | D8 d => D9 d | D9 d => D0 (succ d)
    end in
  match n with
  | O => acc
  | S n => to_uint_little n (succ acc)
  end.

Definition to_uint (n:ℕ) : uint :=
  let rev (d:uint) :=
    let fix revapp (d d':uint): uint :=
      match d with
      | DNil => d'
      | D0 d => revapp d (D0 d') | D1 d => revapp d (D1 d')
      | D2 d => revapp d (D2 d') | D3 d => revapp d (D3 d')
      | D4 d => revapp d (D4 d') | D5 d => revapp d (D5 d')
      | D6 d => revapp d (D6 d') | D7 d => revapp d (D7 d')
      | D8 d => revapp d (D8 d') | D9 d => revapp d (D9 d')
      end in
    (revapp d DNil) in
  (rev (to_uint_little n (D0 DNil))).

Definition of_hexadecimal_uint (d:hexadecimal_uint) :=
  let fix of_hexadecimal_uint_acc (d:hexadecimal_uint)(acc:ℕ) :=
    let sixteen := (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))) in
    match d with
    | xNil => acc
    | x0 d => of_hexadecimal_uint_acc d (tail_mul sixteen acc)
    | x1 d => of_hexadecimal_uint_acc d (S (tail_mul sixteen acc))
    | x2 d => of_hexadecimal_uint_acc d (S (S (tail_mul sixteen acc)))
    | x3 d => of_hexadecimal_uint_acc d (S (S (S (tail_mul sixteen acc))))
    | x4 d => of_hexadecimal_uint_acc d (S (S (S (S (tail_mul sixteen acc)))))
    | x5 d => of_hexadecimal_uint_acc d (S (S (S (S (S (tail_mul sixteen acc))))))
    | x6 d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (tail_mul sixteen acc)))))))
    | x7 d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))
    | x8 d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))
    | x9 d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))
    | xa d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))
    | xb d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))))
    | xc d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))))
    | xd d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))))))
    | xe d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))))))
    | xf d => of_hexadecimal_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))))))))
    end in
  (of_hexadecimal_uint_acc d O).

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
  let rev (d:hexadecimal_uint): hexadecimal_uint :=
    let fix revapp (d d': hexadecimal_uint): hexadecimal_uint :=
      match d with
      | xNil => d'
      | x0 d => revapp d (x0 d') | x1 d => revapp d (x1 d')
      | x2 d => revapp d (x2 d') | x3 d => revapp d (x3 d')
      | x4 d => revapp d (x4 d') | x5 d => revapp d (x5 d')
      | x6 d => revapp d (x6 d') | x7 d => revapp d (x7 d')
      | x8 d => revapp d (x8 d') | x9 d => revapp d (x9 d')
      | xa d => revapp d (xa d') | xb d => revapp d (xb d')
      | xc d => revapp d (xc d') | xd d => revapp d (xd d')
      | xe d => revapp d (xe d') | xf d => revapp d (xf d')
      end in
    (revapp d xNil) in
  (rev (to_hexadecimal_uint_little n (x0 xNil))).

Definition of_num_uint (d:num_uint) :=
  match d with
  | UIntDecimal     d => of_uint d
  | UIntHexadecimal d => of_hexadecimal_uint d
  end.

Definition to_num_dec_uint (n:ℕ) :=
  (UIntDecimal (to_uint n)).

Definition to_num_hex_uint (n:ℕ) :=
  (UIntHexadecimal (to_hexadecimal_uint n)).

Definition of_int (d:int): (option ℕ) :=
  let norm d :=
    let fix nzhead d := match d with
                        | D0 d => nzhead d
                        | _ => d
                        end in
    let unorm d := match nzhead d with
                   | DNil => (D0 DNil)
                   | d => d
                   end in
    match d with
    | dPos d => dPos (unorm d)
    | dNeg d => match nzhead d with
                | DNil => dPos (D0 DNil)
                | d => dNeg d
                end
    end in
  match norm d with
  | dPos u => Some (of_uint u)
  | _ => None
  end.

Definition to_int n := dPos (to_uint n).

Definition of_hexadecimal_int (d:hexadecimal_int): (option ℕ) :=
  let norm (d:hexadecimal_int): hexadecimal_int :=
    let fix nzhead (d:hexadecimal_uint): hexadecimal_uint :=
      match d with
      | x0 d => nzhead d
      | _ => d
      end in
    let unorm (d:hexadecimal_uint): hexadecimal_uint :=
      match nzhead d with
      | xNil => x0 xNil
      | d => d
      end in
    match d with
    | xPos d => xPos (unorm d)
    | xNeg d => match nzhead d with
                | xNil => xPos (x0 xNil)
                | d => xNeg d
                end
    end in
  match norm d with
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

Number Notation NaturalNumber    of_num_uint           to_num_dec_uint
  (abstract after 5000) : nat_scope.

Declare Scope hex_nat_scope.
Delimit Scope hex_nat_scope with hexnat.

Number Notation NaturalNumber    of_num_uint            to_num_hex_uint
  (abstract after 5000) : hex_nat_scope.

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

(* Number Notation NaturalNumber of_num_uint to_num_uint (abstract after 5000) : nat_scope. *)

(* Number Notation NaturalNumber of_num_uint to_num_hex_uint (abstract after 5000) : hexadecimal_int_scope. *)
