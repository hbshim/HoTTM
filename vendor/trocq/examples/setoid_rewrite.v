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

From HoTTM Require Import Foundation.

Section Addition.
  Context (A : Type) (R : EndoRelation A) (add : A → A → A).
  Context (reflexive : ReflexiveRelation.pred R).
  Context (preserves : ∏ x x' y y', R x x' → R y y' → R (add x y) (add x' y')).

  Theorem add_commutes_on_left (commutes : ∏ x y, R (add x y) (add y x)) :
    ∏ x y z, R (add (add x y) z) (add (add y x) z).
  Proof.
    intros x y z. exact (preserves _ _ _ _ (commutes x y) (reflexive z)).
  Qed.
End Addition.
