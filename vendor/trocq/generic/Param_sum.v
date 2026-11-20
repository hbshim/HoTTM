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
Set Asymmetric Patterns.

Inductive sum_R (A A' : Type) (R : A -> A' -> Type) (B B' : Type) (S : B -> B' -> Type)
    : sum A B -> sum A' B' -> Type :=
| inl_R x x' (r : R x x') : sum_R A A' R B B' S (inl x) (inl x')
| inr_R y y' (s : S y y') : sum_R A A' R B B' S (inr y) (inr y').

Elpi derive.param2.register "sum" "sum_R".
Elpi derive.param2.register "inl" "inl_R".
Elpi derive.param2.register "inr" "inr_R".
#[only(trocq_poly)] Elpi derive sum.
Definition Param01_sum := sum_rel01.
