(** Replace the right endpoint of an equality, generating a connecting equality when needed. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 rhs0 m :=
  let (eq, _, a, b) := TacticEnv.equality_goal () in
  Control.once_plus (fun () => change ($eq _ $a $m)) (fun _ =>
    let concat := TacticEnv.term (TacticEnv.eq_op @concat) in
    refine '($concat _ _ _ _ (_ : $eq _ $a $m) (_ : $eq _ $m $b)); Control.cycle 1).
Ltac2 Notation "rhs" m(constr) := rhs0 m.
