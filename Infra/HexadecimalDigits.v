(** * Operations on hexadecimal digits *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Numerals/Hexadecimal.v.
    Digit algorithms adapted from Rocq via Coq-HoTT. Copyright INRIA, CNRS and contributors.
    The Coq Development Team. Modified for Coq-HoTT. HoTTM adaptation dated 2026-12-09.
    GNU Lesser General Public License version 2.1. See docs/licenses/Rocq-LGPL-2.1.txt. *)
From HoTTM.Foundation Require Import BasicTypes.
From HoTTM.Infra Require Export Number.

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
