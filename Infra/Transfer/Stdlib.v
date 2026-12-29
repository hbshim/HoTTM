(*****************************************************************************)
(*                            *                    Trocq                     *)
(*  _______                   *       Copyright (C) 2023 Inria & MERCE       *)
(* |__   __|                  *    (Mitsubishi Electric R&D Centre Europe)   *)
(*    | |_ __ ___   ___ __ _  *       Cyril Cohen <cyril.cohen@inria.fr>     *)
(*    | | '__/ _ \ / __/ _` | *       Enzo Crance <enzo.crance@inria.fr>     *)
(*    | | | | (_) | (_| (_| | *   Assia Mahboubi <assia.mahboubi@inria.fr>   *)
(*    |_|_|  \___/ \___\__, | ************************************************)
(*                        | | * This file is distributed under the terms of  *)
(*                        |_| * GNU Lesser General Public License Version 3  *)
(*                            * see LICENSE file for the text of the license *)
(*****************************************************************************)
From HoTTM.Infra.Tactics Require Export All.
From Trocq Require Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.
#[export] Set Default Proof Mode "Ltac2".

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* These types are checked at registration and instantiated at each use. *)
Definition funext_rule@{i j k} :=
  forall (A : Type@{i}) (B : A -> Type@{j}) (f g : forall x, B x),
    f == g -> Equality.eq@{k} f g.

Definition funext_beta_rule@{i j k} (ext : funext_rule@{i j k}) :=
  forall (A : Type@{i}) (B : A -> Type@{j}) (f g : forall x, B x) (h : f == g),
    Equality.eq@{k} (Homotopy.happly@{i j k} (ext A B f g h)) h.

Definition flip_arguments@{i k | i <= k} (A B : Type@{i}) (P : A -> B -> Type@{k}) :
  (forall (a : A) (b : B), P a b) <->> (forall (b : B) (a : A), P a b).
Proof.
  exists (fun h a b => h b a), (fun h b a => h a b).
  intro h. exact (Equality.refl h).
Defined.
