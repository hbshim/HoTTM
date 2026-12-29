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

From Trocq Require Import Stdlib Hierarchy Param_lemmas.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.

Inductive sigR
  A A' (AR : A -> A' -> Type)
  P P' (PR : forall a a', AR a a' -> P a -> P' a' -> Type) :
    BasicTypes.Sig.Sig A P -> BasicTypes.Sig.Sig A' P' -> Type :=
      | existR a a' (aR : AR a a') p p' (pR : PR a a' aR p p') :
        sigR A A' AR P P' PR (a; p) (a'; p').

Definition sig_map
  (A A' : Type) (AR : Param2a0.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param10.Rel (P a) (P' a')) :
    BasicTypes.Sig.Sig A P -> BasicTypes.Sig.Sig A' P' :=
      fun s => (map AR s.1; map (PR s.1 (map AR s.1) (map_in_R AR s.1 (map AR s.1) idpath)) s.2).

Definition sig_map_in_R
  (A A' : Type) (AR : Param2a0.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param2a0.Rel (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sig A P) (s' : BasicTypes.Sig.Sig A' P'),
      sig_map A A' AR P P' PR s = s' -> sigR A A' AR P P' PR s s'.
Proof.
intros s s' e. refine '(Equality.transport (sigR A A' AR P P' PR s) e _).
destruct s as [x p]. exists (map_in_R AR x _ idpath). apply map_in_R. exact idpath.
Defined.

Arguments rel : simpl never.

Definition sig_R_in_map
  (A A' : Type) (AR : Param40.Rel A A')
  (P : A -> Type) (P' : A' -> Type) (PR : forall a a', AR a a' -> Param2b0.Rel (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sig A P) (s' : BasicTypes.Sig.Sig A' P'),
      sigR A A' AR P P' PR s s' -> sig_map A A' AR P P' PR s = s'.
Proof.
  intros s s' [a a' aR p p' pR].
  revert p' pR. pattern a', aR. apply (weak_ind_map AR a).
  intros p' r. exact (Equality.ap (BasicTypes.Sig.pair _) (R_in_map _ _ _ r)).
Defined.

(* Keep the published universe order. The small target total space at [t]
   can sit strictly below the universe [r] of the relational witness. *)
Definition sig_R_in_mapK@{a b i j src r t rel |
  a <= src, a <= rel, b <= t, b <= rel, i <= src, i <= r,
  j <= t, t <= r, rel <= r}
  (A : Type@{a}) (A' : Type@{b}) (AR : Param40.Rel@{rel} A A')
  (P : A -> Type@{i}) (P' : A' -> Type@{j})
  (PR : forall a a', AR a a' -> Param40.Rel@{r} (P a) (P' a')) :
    forall (s : BasicTypes.Sig.Sig@{src} A P) (s' : BasicTypes.Sig.Sig@{r} A' P'),
      (sig_map_in_R A A' AR P P' PR s s') o
      (sig_R_in_map@{a b i j src r rel r t} A A' AR P P' PR s s') == idmap.
Proof.
  intros s s' [a a' aR p p' pR].
  unfold sig_R_in_map, sig_map_in_R. cbn beta iota.
  revert p' pR.
  refine '(ind_mapP AR a
    (fun b r _ => forall v : P' b, PR a b r p v ->
       sig_map A A' AR P P' _ (a; p) = (b; v)) _
    (fun b r _ lift => forall v (w : PR a b r p v),
       Equality.transport (sigR A A' AR P P' _ (a; p)) (lift v w) _ =
       existR A A' AR P P' _ a b r p v w) _ a' aR).
  intros b r. pattern b, r, (R_in_map (PR a _ (map_in_R AR a _ idpath)) p b r).
  apply (ind_map (PR a _ (map_in_R AR a _ idpath)) p).
  exact idpath.
Qed.
