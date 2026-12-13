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
Import BasicTypes.List.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.
Set Asymmetric Patterns.

#[prefix="list_", only(trocq_poly)] Elpi derive BasicTypes.List.List.

Notation listR := List_R.
Notation nilR := nil_R.
Notation consR := cons_R.

Definition Param42b_list := list_rel42b.
Definition Param2a4_list := list_rel2a4.
Definition Param44_list := list_rel44.

Definition Param_nil : forall (A A' : Type) (AR : Param00.Rel A A'),
 List_R A A' AR (@nil A) (@nil A') := @nil_R.

Definition Param_cons : forall (A A' : Type) (AR : Param00.Rel A A') 
  (a : A) (a' : A') (aR : AR a a')
  (l : List A) (l' : List A') (lR : List_R A A' AR l l'),
      List_R A A' AR (cons a l) (cons a' l') := @cons_R.
