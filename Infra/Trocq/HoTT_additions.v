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
From elpi Require Import elpi.
(* Require Import ssreflect. *)
Require Export HoTTM.Equivalence.

(* Set Universe Polymorphism. *)
(* Unset Universe Minimization ToSet. *)

Definition equiv_pi_sigma {A:Type} {P:A→Type} {Q: ∏ (x:A),((P x) → Type)} :
  (∏ (x:A) (y:P x), (Q x y)) ≃ (∏ (w: ∑ (x:A), P x), Q (pr1 w) (pr2 w)).
Proof.
  unfold hEquivalence. refine '(pair _ _).
  - intros f w. elim w. exact (fun (w1:A) (w2:P w1) => (f w1 w2)).
  - apply qhinv_to_ishae. refine '(pair _ _).
    + intros g. exact (fun x y => g (pair x y)).
    + apply pair.
      * cbv delta [hunit]. exact (fun f => refl f).
      * cbv delta [hcounit]. intros g. rhs g.
        apply funext. intros w. elim w. intros w1 w2.
           exact (refl (g (pair w1 w2))).
Defined.

Lemma equiv_invK {A B:Type} (f : A ≃ B) : (heqv f)∘(heqvInv f) ∼ (id B).
Proof. exact (heqvCounit f). Defined.

Lemma equiv_funK {A B} (f : A ≃ B) : (heqvInv f)∘(heqv f) ∼ (id A).
Proof. exact ((heqvUnit f)⁻¹).

Definition IsFun {A B : Type@{i}} (R : A → B → Type@{i}) :=
  (∏ x, Contr {y | R x y}).

Fact isfun_isprop `{Funext} {A B : Type@{i}} (R : A → B → Type@{i}) :
  IsHProp (IsFun R).
Proof. typeclasses eauto. Defined.

Lemma fun_isfun {A B : Type@{i}} (f : A → B) : IsFun (fun x y => f x = y).
Proof. by move=> x; apply (Build_Contr _ (f x; 1)) => -[y]; elim. Defined.

Lemma isequiv_isfun `{Univalence} {A B : Type@{i}} (f : A → B) :
  IsEquiv f ≃ IsFun (fun x y => f y = x).
Proof. by symmetry; apply equiv_contr_map_isequiv. Defined.

Lemma type_equiv_contr `{Univalence} {A : Type@{i}} :
  A ≃ {P : A → Type | Contr {x : A & P x}}.
Proof.
apply equiv_inverse; unshelve eapply equiv_adjointify.
- move=> [F c].
  eapply pr1, center.
  exact c.
- by move=> a; exists (paths a); apply contr_basedpaths.
- done.
- move=> [P Pc]; unshelve eapply path_sigma. {
    apply: path_arrow => a; apply: equiv_path_universe.
    apply: equiv_inverse; apply: equiv_path_from_contr.
    exact (center {x | P x}).2. }
  by apply: path_contr.
Defined.

Lemma fun_equiv_isfun `{Univalence} {A B : Type} :
  (A → B) ≃ {R : A → B → Type | IsFun R}.
Proof.
have@ fe : Funext by apply: Univalence_implies_Funext.
transitivity (A → {P : B → Type | Contr {y : B & P y}}).
  { apply: equiv_postcompose'; exact type_equiv_contr. }
by apply (equiv_composeR' (equiv_sig_coind _ _)^-1).
Defined.

Lemma equiv_sig_relequiv `{Univalence} {A B : Type@{i}} :
  (A ≃ B) ≃ RelEquiv A B.
Proof.
apply (equiv_composeR' (issig_equiv _ _)^-1).
apply (equiv_compose' issig_relequiv).
apply (equiv_compose' (equiv_sigma_assoc' _ _)^-1).
unshelve eapply equiv_functor_sigma.
- exact: fun_equiv_isfun.
- by move=> f; apply: isequiv_isfun.
- exact: equiv_isequiv.
- by move=> f; apply: equiv_isequiv.
Defined.

Definition apD10_path_pi_cancel `{Funext} :
  ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x} (p : ∏ x, f x = g x),
    apD10 (path_pi f g p) = p.
Proof.
  intros. unfold path_pi.
  apply moveR_equiv_M.
  reflexivity.
Defined.

Definition transport_apD10 :
  ∏ {A : Type} {B : A → Type} {a : A} (P : B a → Type)
         {t1 t2 : ∏ x : A, B x} {e : t1 = t2} {p : P (t1 a)},
    transport (fun (t : ∏ x : A, B x) => P (t a)) e p =
    transport (fun (t : B a) => P t) (apD10 e a) p.
Proof.
  intros A B a P t1 t2 [] p; reflexivity.
Defined.

Definition ap2 : ∏ {A B C : Type} (f : A → B → C) {a1 a2 : A} {b1 b2 : B},
  a1 = a2 → b1 = b2 → f a1 b1 = f a2 b2.
Proof.
  intros A B C f a1 a2 b1 b2 ea eb.
  destruct ea. destruct eb. reflexivity.
Defined.

Definition coe_inverse_cancel {A B} (e : A = B) p: coe e (coe e^ p) = p.
Proof. elim: e p; reflexivity. Defined.

Definition coe_inverse_cancel' {A B} (e : A = B) p :  coe e^ (coe e p) = p.
Proof. elim: e p; reflexivity. Defined.

Definition path_pi_types `{Funext} A F G :
  (∏ (a : A), F a = G a) → (∏ a, F a) = (∏ a, G a).
Proof. by move=> /(path_pi _ _)→. Defined.

Notation "A <--> B" := ((A → B) * (B → A))%type (at level 70) : fibration_scope.

(* TODO: that's an awful name *)
Definition LeftInversesBetween@{i} (A B: Type@{i}) : Type@{i} := {
  f : A → B | {
  g : B → A | (
  ∏ x, g (f x) = x
)}}.
Notation "A <->> B" := (LeftInversesBetween A B) (at level 70) : fibration_scope.

Definition equiv_flip@{i k} (A B : Type@{i}) (P : A → B → Type@{k}) :
  LeftInversesBetween@{k} (∏ (a : A) (b : B), P a b) (∏ (b : B) (a : A), P a b).
Proof. by do 2!exists (fun PAB b a => PAB a b). Defined.

Elpi Command Trocq.missing.
Elpi Accumulate lp:{{
      main [] :-
        coq.locate-all "isequiv_isbiinv" [loc-gref GR|_],
        coq.env.global GR Term,
        @udecl! [] tt [] tt =>
        coq.env.add-const "isequiv_biinv" Term _ @transparent! _.
      main [].
      }}.
Elpi Export Trocq.missing.
Trocq.missing.
