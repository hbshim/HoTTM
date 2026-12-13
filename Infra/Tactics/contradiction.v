(** Eliminate an inhabitant of the empty type into the current goal. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 contradiction0 p :=
  let initial := TacticEnv.term [@HoTTM; @Foundation; @Logic; @initial_to] in
  match p with
  | None => apply $initial
  | Some p => exact ($initial _ $p)
  end.
Ltac2 Notation "contradiction" p(opt(constr)) := contradiction0 p.
