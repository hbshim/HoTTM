(* Compatibility layer with elpi's derive *)
From elpi Require Export elpi.
From Trocq Require Export Stdlib.
From Trocq Require Import HoTTNotations.

Set Universe Polymorphism.

(* Rocq-Elpi's discriminate builds an application with six explicit arguments. *)
Definition derive_ap := @Equality.ap.
Register derive_ap as elpi.derive.eq_f.
Register Equality.eq as elpi.eq.

Definition bool_discr (e : Datatypes.true = Datatypes.false) (T : Type) : T :=
  Equality.transport (B := fun b : bool => if b then BasicTypes.One.One else T) e BasicTypes.One.pt.
Register bool_discr as elpi.bool_discr.
