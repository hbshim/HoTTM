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

From Trocq Require Import Stdlib Hierarchy Param_native Param_lemmas.
Set Asymmetric Patterns.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.

Module Vector.
Import Param_native.Nat.
Local Notation nat := BasicTypes.Nat.Nat.
Local Notation O := BasicTypes.Nat.zero.
Local Notation S := BasicTypes.Nat.succ.
Local Infix "+" := BasicTypes.Nat.add : nat_scope.
Local Open Scope nat_scope.
Local Notation natR := Nat_R.
Local Notation OR := zero_R.
Local Notation SR := succ_R.

(* the standard vector type *)
Inductive t (A : Type) : nat -> Type :=
  | nil : t A O
  | cons : forall (n : nat), A -> t A n -> t A (S n).
Arguments nil {_}.
Arguments cons {_ _}.

Definition hd : forall {A : Type} {n : nat}, t A (S n) -> A :=
  fun A n v =>
    match v in t _ m
    return match m with O => BasicTypes.One.One | S _ => A end
    with
    | nil => BasicTypes.One.pt
    | cons _ a _ => a
    end.

Definition tail : forall {A : Type} {n : nat}, t A (S n) -> t A n :=
  fun A n v =>
    match v in t _ m
    return match m with O => BasicTypes.One.One | S k => t A k end
    with
    | nil => BasicTypes.One.pt
    | cons _ _ v' => v'
    end.

Definition const : forall {A : Type} (a : A) (n : nat), t A n :=
  fun A a =>
    fix F n :=
      match n with
      | O => nil
      | S n' => cons a (F n')
      end.

Definition append :
  forall {A : Type} {n1 n2 : nat} (v1 : t A n1) (v2 : t A n2),
    t A (n1 + n2) :=
  fun A n1 n2 v1 v2 =>
    (fix F n (v : t A n) {struct v} : t A (n + n2) :=
      match v with
      | nil => v2
      | @cons _ n a v => cons a (F n v)
      end) n1 v1.

Lemma append_const {A : Type} (a : A) (n1 n2 : nat) :
  append (const a n1) (const a n2) = const a (n1 + n2).
Proof.
  induction n1.
  - exact idpath.
  - simpl. apply Equality.ap. assumption.
Qed.

Lemma append_comm_cons {A : Type} {n1 n2 : nat} (v1 : t A n1) (v2 : t A n2) (a : A) :
  cons a (append v1 v2) = append (cons a v1) v2.
Proof.
  simpl. exact idpath.
Defined.

(* vector ~ vector *)

Inductive tR (A A' : Type) (AR : A -> A' -> Type) :
  forall (n n' : nat) (nR : natR n n'), t A n -> t A' n' -> Type :=
  | nilR : tR A A' AR O O OR nil nil
  | consR :
    forall
      (n n' : nat) (nR : natR n n') (a : A) (a' : A') (aR : AR a a')
      (v : t A n) (v' : t A' n') (vR : tR A A' AR n n' nR v v'),
        tR A A' AR (S n) (S n') (SR n n' nR) (cons a v) (cons a' v').

Definition map :
  forall (A A' : Type) (AR : Param10.Rel A A') (n n' : nat) (nR : natR n n'),
    t A n -> t A' n' :=
  fun A A' AR =>
    fix F n n' nR :=
      match nR with
      | zero_R => fun _ => nil
      | succ_R m m' mR => fun v => cons (map AR (hd v)) (F m m' mR (tail v))
      end.

Definition t0 {A} (v : t A O) : v = nil := match v in t _ m return
     (match m return t A m -> Type with
       O => fun v => v = nil | S k => fun _ => BasicTypes.One.One end) v
   with nil => (Equality.refl _) | cons _ _ _ => BasicTypes.One.pt end.

Definition tE {A n} (v : t A (S n)) : v = cons (hd v) (tail v) :=
 (match v in t _ m return
     (match m return t A m -> Type with
       O => fun _ => BasicTypes.One.One | S k => fun v => v = (cons (hd v) (tail v))
     end) v
   with nil => BasicTypes.One.pt | cons _ a w => (Equality.refl _) end).

Definition t0P A P (v : t A O) : P nil -> P v := match v in t _ m return
     (match m return t A m -> Type with
       O => fun v => P nil -> P v | S k => fun _ => BasicTypes.One.One end) v
   with nil => idmap | cons _ _ _ => BasicTypes.One.pt end.

Definition tSP A n P : (forall a (v : t A n), P (cons a v)) -> forall v, P v.
Proof. intros step v. exact (Equality.transport P (tE v)^ (step (hd v) (tail v))). Defined.

Definition map_in_R :
  forall
    (A A' : Type) (AR : Param2a0.Rel A A') (n n' : nat) (nR : natR n n')
    (v : t A n) (v' : t A' n'),
      map A A' AR n n' nR v = v' -> tR A A' AR n n' nR v v'.
Proof.
  intros A A' AR n n' nR. induction nR as [|n n' nR ih].
  - intro v. pattern v. apply (t0P A _ v).
    intro v'. pattern v'. apply (t0P A' _ v'). intro e. constructor.
  - intro u. pattern u. apply (tSP A n). intros a v.
    intro u'. pattern u'. apply (tSP A' n'). intros a' v' e.
    constructor.
    + exact (Hierarchy.map_in_R AR a a' (Equality.ap hd e)).
    + exact (ih v v' (Equality.ap tail e)).
Defined.

Local Definition cons_path {A n} {a b : A} {v w : t A n}
  (p : a = b) (q : v = w) : cons a v = cons b w :=
  Equality.ap (fun x => cons x v) p @ Equality.ap (cons b) q.

Local Lemma head_cons_path {A n} {a b : A} {v w : t A n} (p : a = b) (q : v = w) :
  Equality.ap hd (cons_path p q) = p.
Proof. destruct p, q. exact idpath. Defined.

Local Lemma tail_cons_path {A n} {a b : A} {v w : t A n} (p : a = b) (q : v = w) :
  Equality.ap tail (cons_path p q) = q.
Proof. destruct p, q. exact idpath. Defined.

Definition R_in_map :
  forall
    (A A' : Type) (AR : Param2b0.Rel A A') (n n' : nat) (nR : natR n n')
    (v : t A n) (v' : t A' n'),
      tR A A' AR n n' nR v v' -> map A A' AR n n' nR v = v'.
Proof.
  intros A A' AR n n' nR v v' r.
  induction r as [|n n' nR a a' aR v v' vR q].
  - exact idpath.
  - exact (cons_path (R_in_map AR _ _ aR) q).
Defined.

Definition R_in_mapK : forall
    (A A' : Type) (AR : Param44.Rel A A') (n n' : nat) (nR : natR n n')
    (v : t A n) (v' : t A' n') (vR : tR A A' AR n n' nR v v'),
      map_in_R A A' AR n n' nR v v' (R_in_map A A' AR n n' nR v v' vR) = vR.
Proof.
  intros A A' AR n n' nR v v' r.
  induction r as [|n n' nR a a' aR v v' vR ih].
  - exact idpath.
  - pose (p := Hierarchy.R_in_map AR _ _ aR).
    pose (q := R_in_map A A' AR n n' nR v v' vR).
    pose (h := Equality.ap (Hierarchy.map_in_R AR a a') (head_cons_path p q)
               @ Hierarchy.R_in_mapK AR a a' aR).
    pose (k := Equality.ap (map_in_R A A' AR n n' nR v v') (tail_cons_path p q) @ ih).
    exact (Equality.ap (fun r => consR A A' AR n n' nR a a' r v v' _) h
           @ Equality.ap (consR A A' AR n n' nR a a' aR v v') k).
Qed.

Definition tR_sym_f {A A' : Type} (AR : A -> A' -> Type) {n n' : nat} (nR : natR n n')
  {v : t A n} {v' : t A' n'} :
      sym_rel (tR A A' AR n n' nR) v' v -> tR A' A (sym_rel AR) n' n (Nat_sym _ _ nR) v' v.
Proof.
  intro r. induction r.
  - apply nilR.
  - exact (consR A' A (sym_rel AR) _ _ _ _ _ aR _ _ IHr).
Defined.

Definition tR_sym_t {A A' : Type} (AR : A -> A' -> Type) {n n' : nat} (nR : natR n n')
   {v' : t A' n'} {v : t A n} :
    tR A A' AR n n' (Nat_sym _ _ (Nat_sym _ _ nR)) v v' -> tR A A' AR n n' nR v v'.
Proof.
  exact (Equality.transport (fun r => tR A A' AR n n' r v v') (Nat_symK n n' nR)).
Defined.

(* The symmetry of successor indices transports the equality of predecessors
   under succ_R. Transporting a cons witness along it acts on the tail. *)
Local Lemma transport_cons {A A' AR n n'} {h k : natR n n'} (p : h = k)
  a a' aR v v' (w : tR A A' AR n n' h v v') :
  Equality.transport (fun z => tR A A' AR _ _ z (cons a v) (cons a' v'))
    (Equality.transport (fun z => succ_R n n' z = succ_R n n' k) p^ idpath)
    (consR A A' AR n n' h a a' aR v v' w) =
  consR A A' AR n n' k a a' aR v v'
    (Equality.transport (fun z => tR A A' AR n n' z v v') p w).
Proof. destruct p. exact idpath. Defined.

Definition tR_sym_fK {A A' : Type} (AR : A -> A' -> Type) {n n' : nat} (nR : natR n n')
  (v : t A n) (v' : t A' n') (vR : tR A A' AR n n' nR v v') :
  tR_sym_t AR nR (tR_sym_f _ _ (tR_sym_f _ _ vR)) = vR.
Proof.
  induction vR.
  - exact idpath.
  - exact (transport_cons (Nat_symK n n' nR) a a' aR v v' _
           @ Equality.ap (consR A A' AR n n' nR a a' aR v v') IHvR).
Defined.

Definition tR_sym  (A A' : Type) (AR : A -> A' -> Type) (n n' : nat) (nR : natR n n')
   (v' : t A' n') (v : t A n) :
      sym_rel (tR A A' AR n n' nR) v' v <->> tR A' A (sym_rel AR) n' n (Nat_sym _ _ nR) v' v.
Proof.
  refine '(BasicTypes.Sig.pair _ {| Homotopy.RightInverse.inverse := _; Homotopy.RightInverse.counit := _ |}).
  - intro r. exact (tR_sym_t AR nR (tR_sym_f (sym_rel AR) _ r)).
  - apply tR_sym_f.
  - intro vR. exact (tR_sym_fK AR nR v v' vR).
Defined.

Definition Map4 (A A' : Type) (AR : Param44.Rel A A') (n n' : nat) (nR : natR n n') :
  Map4.Has (tR A A' AR n n' nR).
Proof.
  construct.
  - exact (map A A' AR n n' nR).
  - exact (map_in_R A A' AR n n' nR).
  - exact (R_in_map A A' AR n n' nR).
  - exact (R_in_mapK A A' AR n n' nR).
Defined.

Definition Param44 :
  forall (A A' : Type) (AR : Param44.Rel A A') (n n' : nat) (nR : natR n n'),
    Param44.Rel (t A n) (t A' n').
Proof.
  intros A A' AR n n' nR.
  construct.
  - exact (@tR A A' AR n n' nR).
  - exact (Map4 A A' AR n n' nR).
  - refine '(@eq_Map4 _ _
        (sym_rel (tR A A' AR n n' nR))
        (tR A' A (sym_rel AR) n' n (Nat_sym _ _ nR)) _ _).
    + exact (tR_sym A A' AR n n' nR).
    + exact (Map4 A' A (Param44_sym A A' AR) n' n (Nat_sym _ _ nR)).
Defined.

(* append ~ append *)

Definition Param_append
  (A A' : Type) (AR : Param00.Rel A A')
  (n1 n1' : nat) (n1R : natR n1 n1')
  (n2 n2' : nat) (n2R : natR n2 n2')
  (v1 : t A n1) (v1' : t A' n1') (v1R : tR A A' AR n1 n1' n1R v1 v1')
  (v2 : t A n2) (v2' : t A' n2') (v2R : tR A A' AR n2 n2' n2R v2 v2') :
    tR A A' AR (n1 + n2) (n1' + n2') (Param_add n1 n1' n1R n2 n2' n2R)
      (append v1 v2) (append v1' v2').
Proof.
  induction v1R.
  - simpl. exact v2R.
  - simpl. apply consR.
    + exact aR.
    + exact IHv1R.
Defined.

(* const ~ const *)

Definition Param_const
  (A A' : Type) (AR : Param00.Rel A A')
  (a : A) (a' : A') (aR : AR a a')
  (n n' : nat) (nR : natR n n') :
    tR A A' AR n n' nR (const a n) (const a' n').
Proof.
  induction nR; simpl.
  - apply nilR.
  - apply consR.
    * exact aR.
    * exact IHnR.
Defined.

End Vector.
