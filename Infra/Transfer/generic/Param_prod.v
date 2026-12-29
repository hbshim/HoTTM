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

From Trocq Require Import Hierarchy Common.
Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* For independent factors, two forward maps suffice. A dependent second
   component instead takes its input from the relation on the first factor. *)
Definition prod_rel10 (A A' : Type) (r : Param10.Rel A A')
  (B B' : Type) (s : Param10.Rel B B') :
  Param10.Rel (BasicTypes.product A B) (BasicTypes.product A' B') :=
  mkParam10 (fun p => BasicTypes.Sig.pair (map r (BasicTypes.Sig.pr1 p))
                                           (map s (BasicTypes.Sig.pr2 p))).
