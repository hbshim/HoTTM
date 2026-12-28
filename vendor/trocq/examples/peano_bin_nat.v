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

(* the best we can do to link these types is (4,4), but
we only need (2a,3) so it suffices that BinaryNaturals.value is a retraction *)
Definition RN : Param2a3.Rel BinNat BasicTypes.Nat.Nat :=
 SplitSurj.toParamSym {| Homotopy.RightInverse.inverse := BinaryNaturals.value; Homotopy.RightInverse.counit := BinaryNaturals.of_natural_value |}.

(* as 0 and Nsucc appear in the goal, we need to link them with BasicTypes.Nat.Nat constructors *)
(* NB: as these are not type formers, only class (0,0) is required, so these proofs amount to what
   would be done in the context of raw parametricity *)

Definition RN0 : RN 0%binNat 0%nat. Proof. exact (Equality.refl _). Qed.
Definition RNS m n : RN m n -> RN (RocqNumberBridge.BinaryDigits.successor m) (BasicTypes.Nat.succ n). Proof. intro h. exact (Equality.ap RocqNumberBridge.BinaryDigits.successor h). Qed.

Trocq Use RN RN0 RNS.

Lemma N_Srec : forall (P : BinNat -> Type), P binZero ->
 (forall n, P n -> P (RocqNumberBridge.BinaryDigits.successor n)) -> forall n, P n.
Proof.
  trocq.
  (* the output sort of P' is (1,1) because of the covariant and contravariant occurrences of P in
     the input goal; this annotation was made to be definitionally equal to Type: from there,
     the induction principle of BasicTypes.Nat.Nat can be applied directly *)
  exact BasicTypes.Nat.Nat_rect.
Defined.

Print N_Srec.
Print Assumptions N_Srec.
