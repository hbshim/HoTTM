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

From Trocq Require Import Stdlib Hierarchy Database Param_lemmas.

From Trocq.Elpi.generation Extra Dependency "param-forall.elpi" as param_forall_generation.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope param_scope.
  
Definition R_forall@{i j}
  {A A' : Type@{i}} (PA : Param00.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param00.Rel@{j} (B a) (B' a')) :=
    fun f f' => forall a a' aR, (PB a a' aR) (f a) (f' a').

(* MapN for forall *)

(* (00, 00) -> 00 *)
Definition Map0_forall@{i j k | i <= k, j <= k}
  {A A' : Type@{i}} (PA : Param00.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param00.Rel@{j} (B a) (B' a')) :
    Map0.Has@{k} (R_forall@{i j} PA PB).
Proof. constructor. Defined.

(* (02a, 10) -> 1 *)
Definition Map1_forall@{i j k}
  {A A' : Type@{i}} (PA : Param02a.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param10.Rel@{j} (B a) (B' a')) :
    Map1.Has@{k} (R_forall@{i j} PA PB).
Proof.
  constructor.
  exact (fun f a' => map (PB _ _ (comap_in_R _ _ _ (Equality.refl _))) (f (comap PA a'))).
Defined.

(* (04, 2a0) -> 2a0 *)
Definition Map2a_forall@{i j k +}
  {A A' : Type@{i}} (PA : Param04.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param2a0.Rel@{j} (B a) (B' a')) :
    Map2a.Has@{k} (R_forall@{i j} PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_forall@{i j k} PA PB)).
  intros f f' e a a' aR. apply (map_in_R@{j} (PB _ _ _)).
  revert a aR. apply (weak_ind_comap PA a').
  exact (Homotopy.happly e a').
Defined.

(* (02a, 2b0) + funext -> 2b0 *)
Definition Map2b_forall_ext@{i j k}
  {A A' : Type@{i}} (PA : Param02a.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param2b0.Rel@{j} (B a) (B' a'))
  (ext : funext_rule@{i j k}) :
    Map2b.Has@{k} (R_forall@{i j} PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_forall PA PB)).
  - intros f f' fR. apply (ext _ _). intro a'.
    apply (R_in_map (PB _ _ _)). apply fR.
Defined.

(* (04, 30) + funext -> 30 *)
Definition Map3_forall_ext@{i j k +}
  {A A' : Type@{i}} (PA : Param04.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param30.Rel@{j} (B a) (B' a'))
  (ext : funext_rule@{i j k}) :
    Map3.Has@{k} (R_forall@{i j} PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_forall PA PB)).
  - exact (Map2a.map_in_R _ (Map2a_forall PA PB)).
  - intros f f' fR. apply (ext _ _). intro a'.
    apply (R_in_map (PB _ _ _)). apply fR.
Defined.

(* (04, 40) + funext -> 40 *)
Definition Map4_forall_ext@{i j k +}
  {A A' : Type@{i}} (PA : Param04.Rel@{i} A A')
  {B : A -> Type@{j}} {B' : A' -> Type@{j}}
  (PB : forall (a : A) (a' : A'), PA a a' -> Param40.Rel@{j} (B a) (B' a'))
  (ext : funext_rule@{i j k}) (outer : funext_rule@{i k k}) (beta : funext_beta_rule@{i j k} ext) :
    Map4.Has@{k} (R_forall@{i j} PA PB).
Proof.
  exists
    (Map1.map@{k} _ (Map1_forall PA PB))
    (Map3.map_in_R _ (Map3_forall_ext PA PB ext))
    (Map3.R_in_map _ (Map3_forall_ext PA PB ext)).
  intros f f' fR.
  apply (outer _ _). intro a.
  apply (outer _ _). intro a'.
  apply (ext _ _). intro aR.
  cbn [Map3_forall_ext Map3.map_in_R Map3.R_in_map Map2a_forall Map2a.map_in_R
       Map1_forall Map1.map weak_ind_comap].
  refine '(ind_comapP PA a'
    (fun b r _ => map (PB b a' r) (f b) = f' a') _
    (fun b r _ q => map_in_R (PB b a' r) _ _ q = fR b a' r) _ a aR).
  exact (Equality.ap (map_in_R (PB _ _ _) _ _)
           (Homotopy.happly (beta _ _ _ _ _) a')
         @ R_in_mapK (PB _ _ _) _ _ _).
Defined.

(* Param_forallMN : forall A A' AR B B' BR,
     ParamMN.Rel (forall a, B a) (forall a', B' a') *)

Elpi Command genparamforall.
Elpi Accumulate Db trocq.db.
Elpi Accumulate File param_forall_generation.
Elpi Query lp:{{
  coq.univ.new Ui,
  coq.univ.variable Ui Li,
  coq.univ.new Uj,
  coq.univ.variable Uj Lj,
  coq.univ.alg-max Ui Uj Uk,
  % cannot have only 2 binders in the declaration because this line creates a fresh level:
  coq.univ.variable Uk Lk,
  map-class.all-of-kind all Classes,
  std.forall Classes (m\
    std.forall Classes (n\
      generate-param-forall (pc m n) Ui Uj Li Lj Lk
    )
  ).
}}.
