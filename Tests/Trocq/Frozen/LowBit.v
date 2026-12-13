From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Foundation Require Import Equivalence.

(* Store the low bit separately from the unary quotient by two. *)
Inductive Number : Type :=
| even (q : Nat.Nat)
| odd (q : Nat.Nat).

Definition next (v : Number) : Number :=
  match v with even q => odd q | odd q => even (Nat.succ q) end.

Fixpoint encode (n : Nat.Nat) : Number :=
  match n with Nat.zero => even Nat.zero | Nat.succ k => next (encode k) end.

Fixpoint twice (q : Nat.Nat) : Nat.Nat :=
  match q with Nat.zero => Nat.zero | Nat.succ k => Nat.succ (Nat.succ (twice k)) end.

Definition decode (v : Number) : Nat.Nat :=
  match v with even q => twice q | odd q => Nat.succ (twice q) end.

Lemma decode_next (v : Number) : decode (next v) = Nat.succ (decode v).
Proof. destruct v; exact (refl _). Defined.

Lemma decode_encode (n : Nat.Nat) : n = decode (encode n).
Proof.
  induction n as [|k ih].
  - exact (refl _).
  - exact (ap Nat.succ ih · (decode_next (encode k))⁻¹)%_eq.
Defined.

Lemma encode_twice (q : Nat.Nat) : encode (twice q) = even q.
Proof.
  induction q as [|k ih].
  - exact (refl _).
  - exact (ap (fun v => next (next v)) ih).
Defined.

Lemma encode_decode (v : Number) : encode (decode v) = v.
Proof.
  destruct v as [q|q].
  - exact (encode_twice q).
  - exact (ap next (encode_twice q)).
Defined.

Definition encoding : Nat.Nat ≃ Number :=
  sigma_quasi_inverse_iff_equiv.1
    (encode, {| QuasiInverse.inverse := decode; QuasiInverse.unit := decode_encode; QuasiInverse.counit := encode_decode |}).

Univalence Theorem representation : Nat.Nat = Number.
Proof. ua. exact encoding. Defined.
