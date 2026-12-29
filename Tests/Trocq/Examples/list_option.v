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
From Trocq Require Import Trocq HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.
From Trocq Require Import Param_trans Param_list.

Import BasicTypes.List.
Import RocqNumberBridge (option(..)).

Set Universe Polymorphism.

Definition option_to_list {A : Type} (xo : option A) : BasicTypes.List.List A :=
  match xo with
  | None => nil
  | Some x => cons x nil
  end.

Definition list_to_option {A : Type} (l : BasicTypes.List.List A) : option A :=
  match l with
  | nil => None
  | cons x _ => Some x
  end.

Theorem option_to_listR (A : Type) (xo : option A) : list_to_option (option_to_list xo) = xo.
Proof. destruct xo; exact idpath. Qed.

Definition Param_option_list_d (A : Type) : Param42b.Rel (option A) (BasicTypes.List.List A) :=
  SplitInj.toParam {| Homotopy.LeftInverse.inverse := @list_to_option A;
    Homotopy.LeftInverse.unit := fun x => (option_to_listR A x)^ |}.

Definition Param42b_option_list (A A' : Type) (AR : Param42b.Rel A A') :
  Param42b.Rel (option A) (BasicTypes.List.List A').
Proof.
  apply (@Param42b_trans _ (BasicTypes.List.List A)).
  - apply Param_option_list_d.
  - apply (Param42b_list A A' AR).
Defined.
Trocq Use Param42b_option_list.

Definition omap {A B : Type} (f : A -> B) (xo : option A) : option B :=
  match xo with
  | None => None
  | Some x => Some (f x)
  end.

Definition map {A B : Type} (f : A -> B) : BasicTypes.List.List A -> BasicTypes.List.List B :=
  fix F l :=
    match l with
    | nil => nil
    | cons a l => cons (f a) (F l)
    end.

Definition mapR
  (A A' : Type) (AR : Param00.Rel A A')
  (B B' : Type) (BR : Param00.Rel B B')
  (f : A -> B) (f' : A' -> B') (fR : R_arrow AR BR f f')
  (l : BasicTypes.List.List A) (l' : BasicTypes.List.List A') (lR : listR A A' AR l l') :
    listR B B' BR (map f l) (map f' l').
Proof.
  induction lR as [|a a' r xs xs' rs ih].
  - apply nilR.
  - apply consR > [exact (fR a a' r) | exact ih].
Defined.

Lemma option_to_list_map_morph (A B : Type) (f : A -> B) (xo : option A) :
  option_to_list (omap f xo) = map f (option_to_list xo).
Proof. destruct xo; exact idpath. Qed.

Definition omap_map_R
  (A A' : Type) (AR : Param42b.Rel A A')
  (B B' : Type) (BR : Param42b.Rel B B')
  (f : A -> B) (f' : A' -> B') (fR : R_arrow AR BR f f')
  (xo : option A) (l' : BasicTypes.List.List A') (r : Param42b_option_list A A' AR xo l') :
    Param42b_option_list B B' BR (omap f xo) (map f' l').
Proof.
  destruct r as [l [r lR]].
  construct.
  - exact (map f l).
  - split.
    + exact (option_to_list_map_morph A B f xo @ Equality.ap (map f) r).
    + exact (mapR A A' AR B B' BR f f' fR l l' lR).
Defined.
Trocq Use omap_map_R.

Trocq Use Param01_paths.

Theorem map_compose (A B C : Type) (l : BasicTypes.List.List A) (f : A -> B) (g : B -> C) :
  map g (map f l) = map (fun x => g (f x)) l.
Proof.
  induction l; simpl.
  - exact idpath.
  - apply Equality.ap. apply IHl.
Qed.

Goal forall A B C (xo : option A) (f : A -> B) (g : B -> C),
  omap g (omap f xo) = omap (fun x => g (f x)) xo.
Proof.
  trocq.
  apply map_compose.
Qed.
