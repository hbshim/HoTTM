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
From Trocq Require Import Stdlib Trocq.

Set Universe Polymorphism.

Section Inputs.

Declare Scope int_scope.
Delimit Scope int_scope with int.

Variables (int : Type) (zero : int) (add : int -> int -> int) (p : int).
Variables (eqmodp : int -> int -> Type).
Notation "x + y" := (add x%int y%int) : int_scope.
Notation "x == y" := (eqmodp x%int y%int)
  (format "x  ==  y", at level 70) : int_scope.

Variables (eqp_refl : ReflexiveRelation.pred eqmodp).
Variables (eqp_sym : SymmetricRelation.pred eqmodp).
Variables (eqp_trans : TransitiveRelation.pred eqmodp).

Variables add_morph :
  forall m m' : int, (m == m')%int ->
  forall n n' : int, (n == n')%int ->
  (m + n == m' + n')%int.

Definition eqmodp_morph :
  forall m m' : int, (m == m')%int ->
  forall n n' : int, (n == n')%int ->
  (m' == n')%int -> (m == n)%int.
Proof.
  intros m m' Rm n n' Rn Rmn.
  exact (eqp_trans _ _ _ Rm (eqp_trans _ _ _ Rmn (eqp_sym _ _ Rn))).
Qed.

Lemma eqmodp01 :
  forall m m' : int, (m == m')%int ->
  forall n n' : int, (n == n')%int ->
  Param01.Rel (m == n)%int (m' == n')%int.
Proof.
  intros m m' Rm n n' Rn.
  apply (@Param01.BuildRel (m == n)%int (m' == n')%int (fun _ _ => BasicTypes.One.One)).
- constructor.
- constructor. intro mn. exact (eqmodp_morph _ _ Rm _ _ Rn mn).
Qed.

Trocq Use eqmodp01 add_morph.

Variables i : int.
#[local] Definition j := (i + p)%int.
Variables ip : (j == i)%int.
Definition iid : (i == i)%int := eqp_refl i.

Trocq Use ip iid.

Example ipi : (j + i == i + i)%int.
Proof.
trocq.
apply eqp_refl.
Qed.

End Inputs.
Print ipi.
Print Assumptions ipi.
