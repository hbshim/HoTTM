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

Inductive pathsR@{i}
  (A A' : Type@{i}) (AR : A -> A' -> Type@{i}) (x : A) (x' : A') (xR : AR x x') :
  forall (y : A) (y' : A') (yR : AR y y'), x = y -> x' = y' -> Type@{i} :=
    | idpathR : pathsR A A' AR x x' xR x x' xR idpath idpath.

Definition paths_map@{i}
  (A A' : Type@{i}) (AR : Param2b0.Rel@{i} A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') :
    x = y -> x' = y' :=
  fun e => (R_in_map AR x x' xR)^ @ Equality.ap (map AR) e @ (R_in_map AR y y' yR).

(* At the identity square, the two vertical sides p,q have common
   endpoints. Closing the square at q=p and then opening it computes to
   reflexivity by path induction; no uniqueness of paths is used. *)
Section Square.
  Context {B : Type}.
  Local Definition close_square {x y : B} (p : x = y) : p^ @ idpath @ p = idpath.
  Proof. destruct p. exact idpath. Defined.

  Local Definition open_square {x y : B} (p q : x = y)
    (h : p^ @ idpath @ q = idpath) : p = q :=
    Equality.Eq.lcancel p^ (Equality.Eq.linv p
      @ h^ @ Equality.ap (fun z => z @ q) (Equality.Eq.counit p^)^).

  (* Use path induction for the opening's computation at the identity square. *)
  Local Lemma open_close {x y : B} (p : x = y) :
    open_square p p (close_square p) = idpath.
  Proof. destruct p. exact idpath. Defined.
End Square.

Section RelatedPaths.
  Context {A A' : Type} (AR : Param40.Rel A A')
    (x : A) (x' : A') (xR : AR x x').

  Local Definition vertical_path (r : AR x x')
    (h : (R_in_map AR x x' xR)^ @ idpath @ R_in_map AR x x' r = idpath) :
    xR = r :=
    (R_in_mapK AR x x' xR)^
    @ Equality.ap (map_in_R AR x x') (open_square _ _ h)
    @ R_in_mapK AR x x' r.

  Local Lemma vertical_refl :
    vertical_path xR (close_square (R_in_map AR x x' xR)) = idpath.
  Proof.
    pose (k := R_in_mapK AR x x' xR).
    exact (Equality.ap (fun q => k^ @ Equality.ap (map_in_R AR x x') q @ k)
                       (open_close (R_in_map AR x x' xR))
           @ Equality.ap (fun z => z @ k) (Equality.Eq.counit k^)^
           @ Equality.Eq.linv k).
  Defined.
End RelatedPaths.

Definition paths_map_in_R
  (A A' : Type) (AR : Param40.Rel A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') (e : x = y) (e' : x' = y') :
  paths_map A A' AR x x' xR y y' yR e = e' -> pathsR A A' AR x x' xR y y' yR e e'.
Proof.
  revert xR yR. destruct e as [x]. destruct e' as [x']. intros xR r h.
  exact (Equality.transport (B := fun r => pathsR A A' AR x x' xR x x' r idpath idpath)
           (vertical_path AR x x' xR r h) (idpathR A A' AR x x' xR)).
Defined.

Definition paths_R_in_map
  (A A' : Type) (AR : Param2b0.Rel A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') (e : x = y) (e' : x' = y') :
  pathsR A A' AR x x' xR y y' yR e e' -> paths_map A A' AR x x' xR y y' yR e = e'.
Proof. intros []. exact (close_square (R_in_map AR x x' xR)). Defined.

Definition paths_R_in_mapK
  (A A' : Type) (AR : Param40.Rel A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') (e : x = y) (e' : x' = y') u :
  paths_map_in_R A A' AR x x' xR y y' yR e e'
        (paths_R_in_map A A' AR x x' xR y y' yR e e' u) = u.
Proof.
  destruct u.
  exact (Equality.ap (fun q => Equality.transport
           (B := fun r => pathsR A A' AR x x' xR x x' r idpath idpath)
           q (idpathR A A' AR x x' xR)) (vertical_refl AR x x' xR)).
Defined.

Definition Map0_paths
  A A' (AR : Param00.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map0.Has (pathsR A A' AR x x' xR y y' yR).
Proof. constructor. Defined.

Definition Map1_paths
  A A' (AR : Param2b0.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map1.Has (pathsR A A' AR x x' xR y y' yR).
Proof. constructor. exact (paths_map A A' AR x x' xR y y' yR). Defined.

Definition Map2a_paths
  A A' (AR : Param40.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map2a.Has (pathsR A A' AR x x' xR y y' yR).
Proof.
  unshelve econstructor.
  - exact (paths_map A A' AR x x' xR y y' yR).
  - exact (paths_map_in_R A A' AR x x' xR y y' yR).
Defined.

Definition Map2b_paths
  A A' (AR : Param2b0.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map2b.Has (pathsR A A' AR x x' xR y y' yR).
Proof.
  unshelve econstructor.
  - exact (paths_map A A' AR x x' xR y y' yR).
  - exact (paths_R_in_map A A' AR x x' xR y y' yR).
Defined.

Definition Map3_paths
  A A' (AR : Param40.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map3.Has (pathsR A A' AR x x' xR y y' yR).
Proof.
  unshelve econstructor.
  - exact (paths_map A A' AR x x' xR y y' yR).
  - exact (paths_map_in_R A A' AR x x' xR y y' yR).
  - exact (paths_R_in_map A A' AR x x' xR y y' yR).
Defined.

Definition Map4_paths
  A A' (AR : Param40.Rel A A') (x : A) (x' : A') (xR : AR x x')(y : A) (y' : A') (yR : AR y y') :
    Map4.Has (pathsR A A' AR x x' xR y y' yR).
Proof.
  unshelve econstructor.
  - exact (paths_map A A' AR x x' xR y y' yR).
  - exact (paths_map_in_R A A' AR x x' xR y y' yR).
  - exact (paths_R_in_map A A' AR x x' xR y y' yR).
  - exact (paths_R_in_mapK A A' AR x x' xR y y' yR).
Defined.

Definition pathsR_sym@{i} :
  forall (A A' : Type@{i}) (AR : Param01.Rel@{i} A A')
         (a1 : A) (a1' : A') (a1R : AR a1 a1') (a2 : A) (a2' : A') (a2R : AR a2 a2')
         (e' : a1' = a2') (e : a1 = a2),
    sym_rel (pathsR A A' AR a1 a1' a1R a2 a2' a2R) e' e <->>
    pathsR A' A (sym_rel AR) a1' a1 a1R a2' a2 a2R e' e.
Proof.
  intros A A' AR a1 a1' a1R a2 a2' a2R e' e.
  unshelve econstructor.
  - intros []; apply idpathR.
  - unshelve econstructor.
    + intros []; apply idpathR.
    + intros []; exact idpath.
Defined.

Definition Param01_paths@{i}
  (A A' : Type@{i}) (AR : Param02b.Rel@{i} A A')
  (a1 : A) (a1' : A') (a1R : AR a1 a1') (a2 : A) (a2' : A') (a2R : AR a2 a2') :
    Param01.Rel@{i} (a1 = a2) (a1' = a2').
Proof.
  unshelve econstructor.
  - exact (pathsR A A' AR a1 a1' a1R a2 a2' a2R).
  - exact (Map0_paths A A' AR a1 a1' a1R a2 a2' a2R).
  - apply (@eq_Map1 _ _ _ _ (pathsR_sym A A' AR a1 a1' a1R a2 a2' a2R)).
    exact (Map1_paths A' A (Param02b_sym A A' AR) a1' a1 a1R a2' a2 a2R).
Defined.

Definition Param10_paths@{i}
  (A A' : Type@{i}) (AR : Param2b0.Rel@{i} A A')
  (a1 : A) (a1' : A') (a1R : AR a1 a1') (a2 : A) (a2' : A') (a2R : AR a2 a2') :
    Param10.Rel@{i} (a1 = a2) (a1' = a2').
Proof.
  unshelve econstructor.
  - exact (pathsR A A' AR a1 a1' a1R a2 a2' a2R).
  - exact (Map1_paths A A' AR a1 a1' a1R a2 a2' a2R).
  - constructor.
Defined.

(* todo generator *)
