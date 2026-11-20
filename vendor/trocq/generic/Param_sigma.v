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

Require Import ssreflect.
Require Import Stdlib Hierarchy Param_lemmas.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.

Inductive sigR
  A A' (AR : A -> A' -> Type)
  P P' (PR : forall a a', AR a a' -> P a -> P' a' -> Type) :
    BasicTypes.Sig.Sigma A P -> BasicTypes.Sig.Sigma A' P' -> Type :=
      | existR a a' (aR : AR a a') p p' (pR : PR a a' aR p p') :
        sigR A A' AR P P' PR (a; p) (a'; p').

Definition sig_map
  (A A' : Type) (AR : Param2a0.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param10.Rel (P a) (P' a')) :
    BasicTypes.Sig.Sigma A P -> BasicTypes.Sig.Sigma A' P' :=
      fun s => (map AR s.1; map (PR s.1 (map AR s.1) (map_in_R AR s.1 (map AR s.1) idpath)) s.2).

Definition sig_map_in_R
  (A A' : Type) (AR : Param2a0.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param2a0.Rel (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sigma A P) (s' : BasicTypes.Sig.Sigma A' P'),
      sig_map A A' AR P P' PR s = s' -> sigR A A' AR P P' PR s s'.
Proof.
intros s s' e. refine (Equality.transport (B := sigR A A' AR P P' PR s) e _).
destruct s as [x p]. exists (map_in_R AR x _ idpath). apply map_in_R. exact idpath.
Defined.

Arguments rel : simpl never.

Definition sig_R_in_map
  (A A' : Type) (AR : Param40.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param2b0.Rel (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sigma A P) (s' : BasicTypes.Sig.Sigma A' P'),
      sigR A A' AR P P' PR s s' -> sig_map A A' AR P P' PR s = s'.
Proof.
  move=> s s' [a a' aR p p' pR].
  revert p' pR. elim/(ind_map AR): _ aR / _.
  intros p' r. exact (Equality.ap (BasicTypes.Sig.pair _) (R_in_map _ _ _ r)).
Defined.

Definition sig_R_in_mapK
  (A A' : Type) (AR : Param40.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param40.Rel (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sigma A P) (s' : BasicTypes.Sig.Sigma A' P'),
      (sig_map_in_R A A' AR P P' PR s s') o (sig_R_in_map A A' AR P P' PR s s') == idmap.
Proof.
  move=> _ _ [a a' aR p p' pR].
  unfold BasicTypes.Map.compose, sig_R_in_map, sig_map_in_R. cbn beta iota.
  revert p' pR. elim/(ind_mapP AR): _.
  intros b r. elim/(ind_map (PR a _ (map_in_R AR a _ idpath))): _ r / _.
  exact idpath.
Qed.
