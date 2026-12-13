(** Close an equality by reflexivity, optionally supplying its endpoint. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 refl0 argument :=
  Control.enter (fun () =>
    let (ty, point) := match argument with
      | None =>
        let (_, ty, x, y) := TacticEnv.equality_goal () in
        if Constr.equal x y then (ty, x) else Control.zero Match_failure
      | Some a => (Constr.type a, a)
      end in
    let ctor := TacticEnv.term (TacticEnv.equality @refl) in
    exact ($ctor $ty $point)).
Ltac2 Notation "refl" a(opt(open_constr)) := refl0 a.
