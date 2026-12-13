(** Reduce an equality of dependent pairs using the identity type of a dependent sum. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 sig_eq_elim0 () :=
  let (_, _, w, v) := TacticEnv.equality_goal () in
  let name := TacticEnv.equivalence @sig_eq in
  let path := match Env.get name with
    | Some r => let sig_eq := Env.instantiate r in constr:($sig_eq _ _ $w $v)
    | None =>
      (* Before section discharge A and B are in the section context. *)
      let open_name := [@HoTTM; @Foundation; @Equivalence; @SigmaIdentity; @sig_eq] in
      match Env.get open_name with
      | Some r => let sig_eq := Env.instantiate r in constr:($sig_eq $w $v)
      | None => TacticEnv.missing name
      end
    end in
  let transport := TacticEnv.term (TacticEnv.equality @transport) in
  let inv := TacticEnv.term (TacticEnv.eq_op @inv) in
  refine '($transport _ (fun T : Type => T) _ _ ($inv _ _ _ $path) _).
Ltac2 Notation "sig_eq_elim" := sig_eq_elim0 ().
