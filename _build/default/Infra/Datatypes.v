Require Import HoTTM.Equivalence.

#[universes(template)]
Inductive option (A:Type) : Type :=
  | Some : A → option A
  | None : option A.

Arguments Some {A} a.
Arguments None {A}.
