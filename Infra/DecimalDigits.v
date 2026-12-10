(** * Operations on decimal digits *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Numerals/Decimal.v.
    Digit algorithms adapted from Rocq via Coq-HoTT. Copyright INRIA, CNRS and contributors.
    The Coq Development Team. Modified for Coq-HoTT. HoTTM adaptation dated 2026-12-09.
    GNU Lesser General Public License version 2.1. See docs/licenses/Rocq-LGPL-2.1.txt. *)
From HoTTM.Foundation Require Import BasicTypes.
From HoTTM.Infra Require Export Number.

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
