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
From Trocq Require Import Stdlib Trocq.

Set Universe Polymorphism.

(** In this example, we transport the induction principle on natural numbers
  from two equivalent representations of `BinNat`: the unary one `BasicTypes.Nat.Nat` and the binary
  one `BinNat`. We introduce the `Trocq Use` command to register such translations.
  *)
Definition RN : (BinNat <=> BasicTypes.Nat.Nat)%P := Param44_sym _ _ (equiv_to_param BinaryNaturals.encoding).
Trocq Use RN. (* registering related types *)

(** This equivalence proof coerces to a relation of type `BinNat -> BasicTypes.Nat.Nat -> Type`,
  which we show relates the respective zero and successor constants of these
  types: *)
Definition RN0 : RN 0%binNat 0%nat. Proof. exact (Equality.refl _). Defined.
Definition RNS m n : RN m n -> RN (RocqNumberBridge.BinaryDigits.successor m) (BasicTypes.Nat.succ n). Proof. intro h. exact (Equality.ap RocqNumberBridge.BinaryDigits.successor h). Defined.
Trocq Use RN0 RNS. (* registering related constants *)

(** We can now make use of the tactic to prove an induction principle on `BinNat` *)
Lemma N_Srec : forall (P : BinNat -> Type), P 0%binNat ->
    (forall n, P n -> P (RocqNumberBridge.BinaryDigits.successor n)) -> forall n, P n.
Proof. trocq. (* replaces BinNat by BasicTypes.Nat.Nat in the goal *) exact BasicTypes.Nat.Nat_rect. Defined.

(** Inspecting the proof term actually reveals that univalence was not needed in
    the proof of `N_Srec`. The `example` directory of the artifact provides more
    examples, for weaker relations than equivalences, and beyond representation
    independence. *)
Set Printing Depth 20.
Print Assumptions N_Srec.
