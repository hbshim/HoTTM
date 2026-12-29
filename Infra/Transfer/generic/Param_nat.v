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

Trocq Derive BasicTypes.Nat.Nat.

Definition Param2a0_nat := Nat_rel2a0.

Definition Param_add (n n' : BasicTypes.Nat.Nat) (r : Nat_R n n')
  (m m' : BasicTypes.Nat.Nat) (s : Nat_R m m') :
  Nat_R (BasicTypes.Nat.add n m) (BasicTypes.Nat.add n' m').
Proof.
  induction r as [|x y t ih] > [exact s | exact (succ_R _ _ ih)].
Defined.

(** The indexed vector action uses the actual successor comparison in the
    involution law. Keep its transport visible at successor indices. *)
Fixpoint Nat_sym (n n' : BasicTypes.Nat.Nat) (r : Nat_R n n') : Nat_R n' n :=
  match r in Nat_R i j return Nat_R j i with
  | zero_R => zero_R
  | succ_R i j s => succ_R j i (Nat_sym i j s)
  end.

Definition Nat_symK (n n' : BasicTypes.Nat.Nat) (r : Nat_R n n') :
  Equality.eq (Nat_sym n' n (Nat_sym n n' r)) r.
Proof.
  induction r as [|i j s ih].
  - exact (Equality.refl _).
  - exact (Equality.transport (fun z => Equality.eq (succ_R i j z) (succ_R i j s))
             (Equality.Eq.inv ih) (Equality.refl _)).
Defined.
