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

From HoTTM.Mathematics.Arithmetic Require Import BinaryNaturals.

(* The arithmetic development supplies both the computational equivalence
   and the identity of the unary and binary carriers. *)
Example binary_successor (n : ℕ) :
  BinaryNaturals.encoding (Nat.succ n) =
  RocqNumberBridge.BinaryDigits.successor (BinaryNaturals.encoding n) := refl _.

Example binary_representation : ℕ = BinNat := BinaryNaturals.carrier_identity.
