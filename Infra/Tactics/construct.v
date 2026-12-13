(** Apply a constructor and expose every remaining field as a goal. *)
From Ltac2 Require Import Ltac2.

Ltac2 construct0 () := unshelve econstructor.
Ltac2 Notation "construct" := construct0 ().
