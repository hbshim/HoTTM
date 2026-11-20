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

From Trocq Require Import Relnm. 

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Inductive option_R (A A' : Type) (R : A -> A' -> Type) : option A -> option A' -> Type :=
| Some_R x x' (r : R x x') : option_R A A' R (Some x) (Some x')
| None_R : option_R A A' R None None.

Elpi derive.param2.register "option" "option_R".
Elpi derive.param2.register "None" "None_R".
Elpi derive.param2.register "Some" "Some_R".
#[only(trocq_poly)] Elpi derive option.
