(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Corelib.Init Require Logic.
Require Import HoTTM.Foundation.Equality.
Local Notation "x = y" := (Equality.eq x y) : type_scope.

(* The compiled Map records expose Logic.eq. Keep both conversions and
   their computation laws here at the boundary of the native mathematics. *)
Definition to_rocq_eq {A : Type} {x y : A} (p : x = y) : Logic.eq x y.
Proof.
  revert y p. apply (eqBased_rect x). exact (Logic.eq_refl x).
Defined.

Definition from_rocq_eq {A : Type} {x y : A} (p : Logic.eq x y) : x = y.
Proof.
  elim p. exact (refl x).
Defined.

Definition native_roundtrip {A : Type} {x y : A} (p : x = y) :
  from_rocq_eq (to_rocq_eq p) = p.
Proof.
  revert y p. apply (eqBased_rect x). exact (refl _).
Defined.

Definition eq_roundtrip {A : Type} {x y : A} (p : Logic.eq x y) :
  Logic.eq (to_rocq_eq (from_rocq_eq p)) p :=
  match p as q in Logic.eq _ z return Logic.eq (to_rocq_eq (from_rocq_eq q)) q with
  | Logic.eq_refl _ => Logic.eq_refl _
  end.
