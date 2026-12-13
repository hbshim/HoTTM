(** The option type used by the numeral reader for partial conversions to natural numbers. *)
From HoTTM.Foundation Require Export BasicTypes.

Inductive option (A:Type) : Type :=
  | Some : A → option A
  | None : option A.

Arguments Some {A} a.
Arguments None {A}.
