(** Eliminate an equivalence by the HoTTM equivalence induction principle. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 pathelim0 e :=
  let principle := TacticEnv.term (TacticEnv.equivalence @equiv_path_ind) in
  elim $e using $principle.
Ltac2 Notation "pathelim" e(constr) := pathelim0 e.
