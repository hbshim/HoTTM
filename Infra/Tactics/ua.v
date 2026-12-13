(** Apply univalence to reduce an equality of types to an equivalence. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Ltac2 ua0 () :=
  let univalence := TacticEnv.term (TacticEnv.equivalence @ua) in apply $univalence.
Ltac2 Notation "ua" := ua0 ().
Tactic Notation "ua" := ltac2:(ua0 ()).
