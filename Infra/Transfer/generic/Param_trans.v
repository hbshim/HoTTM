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

From Trocq Require Import Stdlib Hierarchy Common Param_lemmas.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.

(* transitivity proofs for Param
 * makes some proofs easier cf example in Vector_tuple.v
 *)

(* Preserve the public universe instance. The middle object and its two
   witnesses inhabit the indicated dependent-sum universes. *)
Definition R_trans@{a b c r s out total pair | b <= total, r <= pair, s <= pair, total <= out, pair <= total}
  {A : Type@{a}} {B : Type@{b}} {C : Type@{c}}
  (R1 : A -> B -> Type@{r}) (R2 : B -> C -> Type@{s}) : A -> C -> Type@{out} :=
  HoTTM.Foundation.Quiver.relation_composite R1 R2.

Definition map_trans {A B C : Type} (R1 : Param10.Rel A B) (R2 : Param10.Rel B C) : A -> C :=
  map R2 o map R1.

Definition map_in_R_trans {A B C : Type} (R1 : Param2a0.Rel A B) (R2 : Param2a0.Rel B C) :
  forall (a : A) (c : C), map_trans R1 R2 a = c -> R_trans R1 R2 a c.
Proof.
  intros a c e; exists (map R1 a); split.
  - apply (map_in_R R1); exact idpath.
  - apply (map_in_R R2); exact e.
Defined.

Definition R_in_map_trans {A B C : Type} (R1 : Param2b0.Rel A B) (R2 : Param2b0.Rel B C) :
  forall (a : A) (c : C), R_trans R1 R2 a c -> map_trans R1 R2 a = c.
Proof.
  intros a c [b [r1 r2]]; apply R_in_map.
  exact (Equality.transport (fun x => R2 x c) (R_in_map R1 a b r1)^ r2).
Defined.

Definition R_in_mapK_trans {A B C : Type} (R1 : Param40.Rel A B) (R2 : Param40.Rel B C) :
  forall (a : A) (c : C) (r : R_trans R1 R2 a c),
    map_in_R_trans R1 R2 a c (R_in_map_trans R1 R2 a c r) = r.
Proof.
  intros a c [b [ab bc]].
  unfold map_in_R_trans, R_in_map_trans.
  revert bc. pattern b, ab, (R_in_map R1 a b ab). apply (ind_map R1 a). intro bc.
  cbn [Equality.Eq.inv Equality.transport].
  exact (Equality.ap (fun z => (map R1 a; (map_in_R R1 a _ idpath; z)))
             (R_in_mapK R2 _ _ bc)).
Qed.

Definition Map0_trans {A B C : Type} (R1 : Param00.Rel A B) (R2 : Param00.Rel B C) :
  Map0.Has (R_trans R1 R2).
Proof. constructor. Defined.

Definition Map1_trans {A B C : Type} (R1 : Param10.Rel A B) (R2 : Param10.Rel B C) :
  Map1.Has (R_trans R1 R2).
Proof. constructor. exact (map_trans R1 R2). Defined.

Definition Map2a_trans {A B C : Type} (R1 : Param2a0.Rel A B) (R2 : Param2a0.Rel B C) :
  Map2a.Has (R_trans R1 R2).
Proof.
  construct.
  - exact (map_trans R1 R2).
  - exact (map_in_R_trans R1 R2).
Defined.

Definition Map2b_trans {A B C : Type} (R1 : Param2b0.Rel A B) (R2 : Param2b0.Rel B C) :
  Map2b.Has (R_trans R1 R2).
Proof.
  construct.
  - exact (map_trans R1 R2).
  - exact (R_in_map_trans R1 R2).
Defined.

Definition Map3_trans {A B C : Type} (R1 : Param30.Rel A B) (R2 : Param30.Rel B C) :
  Map3.Has (R_trans R1 R2).
Proof.
  construct.
  - exact (map_trans R1 R2).
  - exact (map_in_R_trans R1 R2).
  - exact (R_in_map_trans R1 R2).
Defined.

Definition Map4_trans {A B C : Type} (R1 : Param40.Rel A B) (R2 : Param40.Rel B C) :
  Map4.Has (R_trans R1 R2).
Proof.
  construct.
  - exact (map_trans R1 R2).
  - exact (map_in_R_trans R1 R2).
  - exact (R_in_map_trans R1 R2).
  - exact (R_in_mapK_trans R1 R2).
Defined.

Definition R_trans_sym {A B C : Type} (R1 : Param00.Rel A B) (R2 : Param00.Rel B C) :
  forall (c : C) (a : A),
    sym_rel (R_trans R1 R2) c a <->> R_trans (sym_rel R2) (sym_rel R1) c a.
Proof.
  intros c a.
  unfold sym_rel, R_trans.
  refine '(BasicTypes.Sig.pair _ {| Homotopy.RightInverse.inverse := _; Homotopy.RightInverse.counit := _ |}).
  - intros [b [r2 r1]]. exact (b; (r1; r2)).
  - intros [b [r1 r2]]. exact (b; (r2; r1)).
  - intros [b [r2 r1]]; exact idpath.
Defined.

Definition Param44_trans {A B C : Type} : Param44.Rel A B -> Param44.Rel B C -> Param44.Rel A C.
Proof.
  intros R1 R2.
  construct.
  - exact (R_trans R1 R2).
  - exact (Map4_trans R1 R2).
  - refine '(@eq_Map4 _ _ (sym_rel (R_trans R1 R2)) (R_trans (sym_rel R2) (sym_rel R1)) _ _).
    + exact (R_trans_sym R1 R2).
    + exact (Map4_trans (Param44_sym B C R2) (Param44_sym A B R1)).
Defined.

Definition Param42b_trans {A B C : Type} :
  Param42b.Rel A B -> Param42b.Rel B C -> Param42b.Rel A C.
Proof.
  intros R1 R2.
  construct.
  - exact (R_trans R1 R2).
  - exact (@Map4_trans A B C R1 R2).
  - refine '(@eq_Map2b _ _ (sym_rel (R_trans R1 R2)) (R_trans (sym_rel R2) (sym_rel R1)) _ _).
    + exact (R_trans_sym R1 R2).
    + exact (Map2b_trans (Param02b_sym B C R2) (Param02b_sym A B R1)).
Defined.
