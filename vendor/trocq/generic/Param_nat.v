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

#[only(trocq_poly)] Elpi derive BasicTypes.Nat.Nat.

Definition Param2a0_nat := Nat_rel2a0.

Definition Param_add (n n' : BasicTypes.Nat.Nat) (r : Nat_R n n')
  (m m' : BasicTypes.Nat.Nat) (s : Nat_R m m') :
  Nat_R (BasicTypes.Nat.add n m) (BasicTypes.Nat.add n' m').
Proof.
  induction r as [|x y t ih] > [exact s | exact (succ_R _ _ ih)].
Defined.
