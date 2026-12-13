(** Reverse an equality goal by applying inversion. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 inverse0 () :=
  let (eq, _, a, b) := TacticEnv.equality_goal () in
  let inv := TacticEnv.term (TacticEnv.eq_op @inv) in
  refine '($inv _ _ _ (_ : $eq _ $b $a)).
Ltac2 Notation "inverse" := inverse0 ().
