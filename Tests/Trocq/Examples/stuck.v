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
From Trocq Require Import Trocq Param_list.

Import BasicTypes.List.
Import RocqNumberBridge (option(..)).

Set Universe Polymorphism.

Section Inputs.

Declare Scope int_scope.
Delimit Scope int_scope with int.
Delimit Scope int_scope with ℤ.
Local Open Scope int_scope.
Declare Scope Zmodp_scope.
Delimit Scope Zmodp_scope with Zmodp.
Local Open Scope Zmodp_scope.

Definition binop_param {X X'} RX {Y Y'} RY {Z Z'} RZ
   (f : X -> Y -> Z) (g : X' -> Y' -> Z') :=
  forall x x', RX x x' -> forall y y', RY y y' -> RZ (f x y) (g x' y').

(***
The carrier, operations and compatibility laws are inputs to this example.
**)
Universe input.
Variables (int : Type@{input}) (zero : int) (add : int -> int -> int)
      (mul : int -> int -> int) (one : int).
Variables (addC : forall m n, add m n = add n m).
Variables (Zmodp : Type) (zerop : Zmodp) (addp : Zmodp -> Zmodp -> Zmodp)
      (mulp : Zmodp -> Zmodp -> Zmodp) (onep : Zmodp).
Variables (modp : int -> Zmodp) (reprp : Zmodp -> int)
      (reprpK : forall x, modp (reprp x) = x).

Definition eqmodp (x y : int) := modp x = modp y.

Definition Rp := SplitSurj.toParamSym {| Homotopy.RightInverse.inverse := reprp; Homotopy.RightInverse.counit := reprpK |}.

Variables Rzero : Rp zerop zero.
Variables Radd : binop_param Rp Rp Rp addp add.
Variables paths_to_eqmodp : binop_param Rp Rp (fun X Y : Type => BasicTypes.Sig.Sig (X -> Y) (fun _ => Y -> X))%type (@Equality.eq Zmodp) eqmodp.

Trocq Use Rp Param01_paths Param10_paths Radd Rzero Param_cons Param_nil.

Section Stuck.

Trocq Use Param44_list.
Goal forall (l : BasicTypes.List.List Zmodp), l = l.
Fail trocq.
Abort.

End Stuck.

Section Works.

Trocq Use Param2a4_list.
Goal forall (l : BasicTypes.List.List Zmodp), l = l.
trocq. intro l. exact (Equality.refl l).
Qed.

End Works.

End Inputs.
