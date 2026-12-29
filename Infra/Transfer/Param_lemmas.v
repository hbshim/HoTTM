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

From Trocq Require Import Stdlib Hierarchy.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.
Local Open Scope param_scope.

(* Eliminate first the graph path and then the section identifying the
   reconstructed relation witness. The second eliminator follows the same
   two inductions with a motive depending on the result of the first. *)
Section GraphInduction.
  Universe i j.
  Context {B : Type@{i}} (x : B) (R : B -> Type@{i})
    (s : forall y, x = y -> R y)
    (P : forall y, R y -> x = y -> Type@{j})
    (base : P x (s x idpath) idpath).

  Local Definition graph_ind y (p : x = y) r (k : s y p = r) : P y r p :=
    Equality.transport (fun z => P y z p) k
      (Equality.eq_dom_rect x (fun y p => P y (s y p) p) base y p).

  Local Definition graph_indP (Q : forall y r p, P y r p -> Type@{j})
    (q : Q x (s x idpath) idpath base) y (p : x = y) r (k : s y p = r) :
    Q y r p (graph_ind y p r k).
  Proof.
    revert r k. apply (Equality.eq_dom_rect (s y p)).
    revert y p. apply (Equality.eq_dom_rect x). exact q.
  Defined.
End GraphInduction.

Lemma ind_map@{i j +} {A A' : Type@{i}} (AR : Param40.Rel@{i} A A') a
  (P : forall a', AR a a' -> map AR a = a' -> Type@{j}) :
  (P (map AR a) (map_in_R AR a (map AR a) (Equality.refl _)) (Equality.refl _)) ->
  forall a' aR, P a' aR (R_in_map AR a a' aR).
Proof.
  intros base a' r.
  exact (graph_ind (map AR a) (fun y => AR a y) (map_in_R AR a)
           P base a' (R_in_map AR a a' r) r (R_in_mapK AR a a' r)).
Defined.

Lemma ind_mapP@{i j +} {A A' : Type@{i}} (AR : Param40.Rel@{i} A A') (a : A)
  (P : forall a', AR a a' -> map@{i} AR a = a' -> Type@{j})
  (P1 : P (map@{i} AR a) (map_in_R@{i} AR a (map@{i} AR a) (Equality.refl _)) (Equality.refl _))
  (Q : forall a' aR e, P a' aR e -> Type@{j}) :
   Q (map@{i} AR a) (map_in_R@{i} AR a (map@{i} AR a) (Equality.refl _)) (Equality.refl _) P1 ->
  forall a' aR,
     Q a' aR (R_in_map@{i} AR a a' aR) (@ind_map A A' AR a P P1 a' aR).
Proof.
  intros base a' r.
  exact (graph_indP (map AR a) (fun y => AR a y) (map_in_R AR a)
           P P1 Q base a' (R_in_map AR a a' r) r (R_in_mapK AR a a' r)).
Defined.

Lemma weak_ind_map@{i j +} {A A' : Type@{i}} (AR : Param40.Rel@{i} A A') a
  (P : forall a', AR a a' -> Type@{j}) :
  (P (map AR a) (map_in_R AR a (map AR a) (Equality.refl _))) ->
  forall a' aR, P a' aR.
Proof. exact (ind_map AR a (fun b r _ => P b r)). Defined.

Lemma ind_comap@{i j +} {A A' : Type@{i}} (AR : Param04.Rel@{i} A A') a'
  (P : forall a, AR a a' -> comap AR a' = a -> Type@{j}) :
  (P (comap AR a') (comap_in_R AR a' (comap AR a') (Equality.refl _)) (Equality.refl _)) ->
  forall a aR, P a aR (R_in_comap AR a' a aR).
Proof.
  intros base a r.
  exact (graph_ind (comap AR a') (fun y => AR y a') (comap_in_R AR a')
           P base a (R_in_comap AR a' a r) r (R_in_comapK AR a' a r)).
Defined.

Lemma ind_comapP@{i j +} {A A' : Type@{i}} (AR : Param04.Rel@{i} A A') a'
  (P : forall a, AR a a' -> comap AR a' = a -> Type@{j})
  (P1 : P (comap@{i} AR a') (comap_in_R@{i} AR a' (comap@{i} AR a') (Equality.refl _)) (Equality.refl _))
  (Q : forall a aR e, P a aR e -> Type@{j}) :
   Q (comap@{i} AR a') (comap_in_R@{i} AR a' (comap@{i} AR a') (Equality.refl _)) (Equality.refl _) P1 ->
  forall a aR,
     Q a aR (R_in_comap@{i} AR a' a aR) (@ind_comap A A' AR a' P P1 a aR).
Proof.
  intros base a r.
  exact (graph_indP (comap AR a') (fun y => AR y a') (comap_in_R AR a')
           P P1 Q base a (R_in_comap AR a' a r) r (R_in_comapK AR a' a r)).
Defined.

Lemma weak_ind_comap@{i j +} {A A' : Type@{i}} (AR : Param04.Rel@{i} A A') a'
  (P : forall a, AR a a' -> Type@{j}) :
  (P (comap AR a') (comap_in_R AR a' (comap AR a') (Equality.refl _))) ->
  forall a aR, P a aR.
Proof. exact (ind_comap AR a' (fun a r _ => P a r)). Defined.

Definition map_ind@{i j +} {A A' : Type@{i}} {PA : Param40.Rel@{i} A A'}
    (a : A) (a' : A') (aR : PA a a')
    (P : forall (a' : A'), PA a a' -> Type@{j})  :
   P a' aR -> P (map PA a) (map_in_R PA a (map PA a) idpath).
Proof.
  exact (weak_ind_map PA a (fun b r => P b r -> P _ (map_in_R PA a _ idpath))
           (fun x => x) a' aR).
Defined.

Definition comap_ind@{i j +} {A A' : Type@{i}} {PA : Param04.Rel@{i} A A'}
    (a : A) (a' : A') (aR : PA a a')
    (P : forall (a : A), PA a a' -> Type@{j})  :
   P a aR -> P (comap PA a') (comap_in_R PA a' (comap PA a') idpath).
Proof.
  exact (weak_ind_comap PA a' (fun b r => P b r -> P _ (comap_in_R PA a' _ idpath))
           (fun x => x) a aR).
Defined.

(* A section of the pointwise comparison suffices even at Map4. *)
Section ChangeRelation.
  Import Homotopy.
  Universe i.
  Context {A B : Type@{i}} {R S : A -> B -> Type@{i}}.

  Definition eq_Map0 (h : forall a b, R a b <->> S a b) : Map0.Has S -> Map0.Has R.
  Proof.
    intros []. exact (@Map0.BuildHas A B R).
  Defined.

  Definition eq_Map1 (h : forall a b, R a b <->> S a b) : Map1.Has S -> Map1.Has R.
  Proof.
    intros [f]. exact (@Map1.BuildHas A B R f).
  Defined.

  Definition eq_Map2a (h : forall a b, R a b <->> S a b) : Map2a.Has S -> Map2a.Has R.
  Proof.
    intros [f into]. exact (@Map2a.BuildHas A B R f
      (fun a b p => (h a b).1 (into a b p))).
  Defined.

  Definition eq_Map2b (h : forall a b, R a b <->> S a b) : Map2b.Has S -> Map2b.Has R.
  Proof.
    intros [f out]. exact (@Map2b.BuildHas A B R f
      (fun a b r => out a b ((h a b).2 r))).
  Defined.

  Definition eq_Map3 (h : forall a b, R a b <->> S a b) : Map3.Has S -> Map3.Has R.
  Proof.
    intros [f into out]. exact (@Map3.BuildHas A B R f
      (fun a b p => (h a b).1 (into a b p))
      (fun a b r => out a b ((h a b).2 r))).
  Defined.

  Definition eq_Map4 (h : forall a b, R a b <->> S a b) : Map4.Has S -> Map4.Has R.
  Proof.
    intros [f into out section]. exact (@Map4.BuildHas A B R f
      (fun a b p => (h a b).1 (into a b p))
      (fun a b r => out a b ((h a b).2 r))
      (fun a b r => Equality.ap (h a b).1 (section a b ((h a b).2 r))
                    @ Homotopy.RightInverse.counit _ (h a b).2 r)).
  Defined.

End ChangeRelation.

Register eq_Map0 as trocq.eq_map0.
Register eq_Map1 as trocq.eq_map1.
Register eq_Map2a  as trocq.eq_map2a.
Register eq_Map2b  as trocq.eq_map2b.
Register eq_Map3 as trocq.eq_map3.
Register eq_Map4 as trocq.eq_map4.

Section propRel.

  Variable A : Type.

  Variable AR : A -> A -> Type.
  Hypothesis AR_refl : forall a : A, AR a a.
  Hypothesis AR_eqb : forall a1 a2 : A, AR a1 a2 -> a1 = a2.
  Hypothesis rel_refl_uniq : forall (a : A) (r1 : AR a a), r1 = (AR_refl a).

  Definition eqb_AR a b (p : a = b) : AR a b :=
    Equality.transport (AR a) p (AR_refl a).

  Lemma AR_irrel a b (r1 r2 : AR a b) : r1 = r2.
  Proof.
    assert (p : a = b) by exact (AR_eqb a b r1). revert r1 r2.
    refine '(Equality.transport (fun b => forall r1 r2 : AR a b, r1 = r2) p _).
    intros u v. exact (rel_refl_uniq a u @ (rel_refl_uniq a v)^).
  Defined.

  Lemma Map4_AR : Map4.Has AR.
  Proof.
    construct.
    - exact idmap.
    - apply eqb_AR.
    - apply AR_eqb.
    - intros. apply AR_irrel.
  Qed.

  Lemma AR_sym : forall a1 a2, AR a1 a2 -> AR a2 a1.
  Proof. intros a b r. exact (eqb_AR b a (AR_eqb a b r)^). Qed.

  Lemma AR_sym_R : forall (a1 a2 : A), sym_rel AR a1 a2 <->> AR a1 a2.
  Proof.
    intros a1 a2. refine '(BasicTypes.Sig.pair _ {| Homotopy.RightInverse.inverse := _; Homotopy.RightInverse.counit := _ |}).
    - apply AR_sym.
    - apply AR_sym.
    - intro r. apply AR_irrel.
  Qed.

  Lemma Param44_AR : Param44.Rel A A.
  Proof.
    construct.
    - exact AR.
    - exact Map4_AR.
    - apply (fun e => @eq_Map4 _ _ (sym_rel AR) AR e Map4_AR).
      apply AR_sym_R.
   Qed.

End propRel.

Section RmmRK.

  Variable A B : Type.
  Variable R : A -> B -> Type.
  Variable map : A -> B.
  Variable map_in_R : forall x y, map x = y -> R x y.
  Variable R_in_map : forall x y, R x y -> map x = y.
  Variable mRRmK : forall x y (r : R x y), map_in_R _ _ (R_in_map _ _ r) = r.

  (* Every endomorphism of the based path family has the form p ↦ l · p.
     The given section makes this endomorphism idempotent, hence l · l = l. *)
  Local Definition shape a b (p : map a = b) :
    R_in_map a b (map_in_R a b p) =
    R_in_map a (map a) (map_in_R a (map a) idpath) @ p.
  Proof.
    revert b p. apply (Equality.eq_dom_rect (map a)). apply Equality.Eq.counit.
  Defined.

  Definition RmmRK a b (p : map a = b) : R_in_map a b (map_in_R a b p) = p.
  Proof.
    pose (c := map_in_R a (map a) idpath).
    pose (l := R_in_map a (map a) c).
    assert (k : l = idpath).
    { apply (Equality.Eq.rcancel l).
      exact ((shape a (map a) l)^ @ Equality.ap (R_in_map a (map a)) (mRRmK a (map a) c)
             @ (Equality.Eq.unit l)^). }
    exact (shape a b p @ Equality.ap (fun q => q @ p) k @ Equality.Eq.unit p).
  Defined.

End RmmRK.
Section Genthm722.

  Variable A B : Type.
  Variable R : A -> B -> Type.
  Variable m : A -> B.
  Variable Rrefl : forall x y, m x = y -> R x y. (* 2a *)
  Variable imp : forall x y, R x y -> m x = y. (* 2b *)
  Variable MereR : forall x y (r1 r2 : R x y), r1 = r2.

  Lemma UIP_MA x b (p q : m x = b) : p = q.
  Proof.
    pose (other := RmmRK A B R m Rrefl imp
      (fun a b r => MereR a b (Rrefl a b (imp a b r)) r)).
    exact ((other x b p)^ @ Equality.ap (imp x b) (MereR x b _ _) @ other x b q).
  Defined.

  Section surj.

    Hypothesis comap : B -> A.
    Hypothesis corefl : forall b, R (comap b) b.

    Lemma UIP_B : forall (x y : B) (p q : x = y), p = q.
    Proof.
      intros x y. exact (Equality.transport (fun z => forall p q : z = y, p = q)
        (imp _ _ (corefl x)) (UIP_MA (comap x) y)).
    Qed.

  End surj.

End Genthm722.

Section thm722.

    Variable A : Type.
    Variable R : A -> A -> Type.
    Variable rrefl : forall x, R x x. (* 2a *)
    Definition rrefl' : forall x y, x = y -> R x y.
    exact (fun x y p => Equality.transport (R x) p (rrefl x)).
    Defined.
    Variable imp : forall x y, R x y -> x = y.  (* 2b *)
    Variable mereR : forall x y (r1 r2 : R x y), r1 = r2.

    Lemma uip_a (x y : A) (p q : x = y) : p = q.
    Proof.
    apply (UIP_MA A A R (fun x : A => x) rrefl' imp).
    intros. apply mereR.
    Qed.

End thm722.
