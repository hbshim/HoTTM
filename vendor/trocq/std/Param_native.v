(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Trocq Require Import Relnm.
From Trocq Require Param_Empty Param_bool Param_nat Param_sum Param_option.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Module Zero := Param_Empty.
Module Two := Param_bool.
Module Nat := Param_nat.
Module Sum := Param_sum.
Module Option := Param_option.

Module One.
  #[only(trocq_poly)] Elpi derive BasicTypes.One.One.
End One.
