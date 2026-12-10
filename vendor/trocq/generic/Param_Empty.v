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

From Trocq Require Import HoTTNotations Relnm. 

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* The binary relation on False eliminates into Type at the requested level. *)
Inductive EmptyR : Empty -> Empty -> Type := .
Elpi derive.param2.register "False" "EmptyR".

#[prefix="Empty_", only(trocq_poly)] Elpi derive Empty.
(* Derive the remaining stock utilities after the relation hierarchy is registered. *)
#[prefix="Empty_"] Elpi derive Empty.
Definition Param01_Empty := Empty_rel01.
Definition Param10_Empty := Empty_rel10.

