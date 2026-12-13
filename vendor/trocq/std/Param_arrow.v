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

From Trocq.Elpi.generation Extra Dependency "param-arrow.elpi" as param_arrow_generation.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope param_scope.

(* relation for arrow *)

Definition R_arrow@{i j}
  {A A' : Type@{i}} (PA : Param00.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param00.Rel@{j} B B') :=
    fun f f' => forall a a', PA a a' -> PB (f a) (f' a').

(* MapN for arrow *)

(* (00, 00) -> 00 *)
Definition Map0_arrow@{i j k | i <= k, j <= k}
  {A A' : Type@{i}} (PA : Param00.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param00.Rel@{j} B B') :
    Map0.Has@{k} (R_arrow PA PB).
Proof. exists. Defined.

(* (01, 10) -> 10 *)
Definition Map1_arrow@{i j k}
  {A A' : Type@{i}} (PA : Param01.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param10.Rel@{j} B B') :
    Map1.Has@{k} (R_arrow PA PB).
Proof.
  exists; exact (fun f a' => map PB (f (comap PA a'))).
Defined.

(* (02b, 2a0) -> 2a0 *)
Definition Map2a_arrow@{i j k}
  {A A' : Type@{i}} (PA : Param02b.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param2a0.Rel@{j} B B') :
    Map2a.Has@{k} (R_arrow PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_arrow@{i j k} PA PB)).
  intros f f' e a a' aR. apply (map_in_R@{j} PB).
  exact (Equality.ap@{k} (fun x => map PB (f x)) (R_in_comap PA a' a aR)^
         @ Homotopy.happly e a').
Defined.

(* (02a, 2b0) + concrete extensionality for the target function space *)
Definition Map2b_arrow_ext@{i j k}
  {A A' : Type@{i}} (PA : Param02a.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param2b0.Rel@{j} B B')
  (ext : funext_rule@{i j k}) :
    Map2b.Has@{k} (R_arrow PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_arrow PA PB)).
  intros f f' fR. apply (ext _ _). intro a'.
  exact (R_in_map PB _ _ (fR _ a' (comap_in_R PA _ _ idpath))).
Defined.

(* (03, 30) + funext -> 30 *)
Definition Map3_arrow_ext@{i j k}
  {A A' : Type@{i}} (PA : Param03.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param30.Rel@{j} B B')
  (ext : funext_rule@{i j k}) :
    Map3.Has@{k} (R_arrow PA PB).
Proof.
  exists (Map1.map@{k} _ (Map1_arrow PA PB)).
  - exact (Map2a.map_in_R _ (Map2a_arrow PA PB)).
  - intros f f' fR. apply (ext _ _). intro a'.
    exact (R_in_map PB _ _ (fR _ a' (comap_in_R PA _ _ idpath))).
Defined.

(* (04, 40) + funext -> 40 *)
Definition Map4_arrow_ext@{i j k +}
  {A A' : Type@{i}} (PA : Param04.Rel@{i} A A')
  {B B' : Type@{j}} (PB : Param40.Rel@{j} B B')
  (ext : funext_rule@{i j k}) (outer : funext_rule@{i k k}) (beta : funext_beta_rule@{i j k} ext) :
    Map4.Has@{k} (R_arrow PA PB).
Proof.
  exists
    (Map1.map@{k} _ (Map1_arrow PA PB))
    (Map2a.map_in_R _ (Map2a_arrow PA PB))
    (Map2b.R_in_map _ (Map2b_arrow_ext PA PB ext)).
  intros f f' fR.
  apply (outer _ _). intro a.
  apply (outer _ _). intro a'.
  apply (ext _ _). intro aR.
  cbn [Map2a_arrow Map2a.map_in_R Map2b_arrow_ext Map2b.R_in_map Map1_arrow Map1.map].
  pattern a, aR, (R_in_comap PA a' a aR). apply (ind_comap PA a').
  pose (h := fun x => R_in_map PB _ _ (fR _ x (comap_in_R PA _ _ idpath))).
  exact (Equality.ap (map_in_R PB _ _)
           (Equality.Eq.unit _ @ Homotopy.happly (beta _ _ _ _ h) a')
         @ R_in_mapK PB _ _ _).
Defined.

(* Param_arrowMN : forall A A' AR B B' BR, ParamMN.Rel (A -> B) (A' -> B') *)

Elpi Command genparamarrow.
Elpi Accumulate Db trocq.db.
Elpi Accumulate File param_arrow_generation.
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
      generate-param-arrow (pc m n) Ui Uj Li Lj Lk
    )
  ).
}}.
