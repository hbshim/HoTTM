From HoTTM.Tests.Integration Require Import ForeignSorts.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra.Tactics Require Import All.

Local Ltac2 expect_rules path names :=
  let found := List.map (fun (r, _) => EqElim.name r) (EqElim.candidates path) in
  Control.assert_true (List.equal Ident.equal found names).

Local Ltac2 same_hyp (i, b, t) (j, c, u) :=
  Bool.and (Ident.equal i j)
    (Bool.and (Option.equal Constr.equal b c) (Constr.equal t u)).

Local Ltac2 check_query path :=
  let hyps := Control.hyps () in
  let goal := Control.goal () in
  eq_elim? $path;
  Control.assert_true (List.equal same_hyp hyps (Control.hyps ()));
  Control.assert_true (Constr.equal goal (Control.goal ())).

(* Equality.ap_id: the motive mentions p. Replay the ordinary command and
   compare its proof with the existing, default elimination, even on open p. *)
Definition selected_ap_id {A : Type} {x y : A} (p : x = y) : ap (id A) p = p.
Proof.
  expect_rules @p [@eq_rect; @eq_dom_rect].
  check_query @p. Fail eq_elim p.
  elim p using @HoTTM.Foundation.Equality.eq_rect.
  change (∏ z : A, ap (id A) (refl z) = refl z).
  intro z. exact (refl (refl z)).
Defined.

Example selected_ap_id_agrees {A : Type} (x y : A) (p : x = y) :
  selected_ap_id p = ap_id p := refl _.

(* Equivalence.based_equalities_are_contractible uses the based rule. Here both motives
   check, so the proof explicitly selects the fixed initial endpoint. *)
Definition selected_contraction {A : Type} (x y : A) (p : x = y) :
  (x, refl x) = (y, p) :> (∑ z : A, x = z).
Proof.
  expect_rules @p [@eq_rect; @eq_dom_rect]. check_query @p. Fail eq_elim p.
  elim p using @HoTTM.Foundation.Equality.eq_dom_rect.
  change ((x, refl x) = (x, refl x) :> (∑ z : A, x = z)).
  exact (refl _).
Defined.

Example selected_contraction_computes {A : Type} (x : A) :
  selected_contraction x x (refl x) = refl (x, refl x) := refl _.

(* Replay the projection lemma used in the proof of happly_funext, with
   the actual sections and projection from the foundational development. *)
Example selected_happly_project {A : Type} {B : A → Type} (f : ∏ x : A, B x)
  (s : Equivalence.based_section f) (p : Equivalence.reflexive_section f = s) :
  happly (ap (Equivalence.project_section f) p) = (λ x ↦ (s x).2).
Proof. expect_rules @p [@eq_dom_rect]. check_query @p. eq_elim p. exact (refl _). Defined.

(* w is fixed at this particular y and p. Only the user reverts it. *)
Example dependent_hypothesis {A : Type} (x y : A) (p : x = y)
  (P : ∏ z : A, x = z → Type) (w : P y p)
  (Q : ∏ z q, P z q → Type) (base : ∏ u, Q x (refl x) u) : Q y p w.
Proof.
  expect_rules @p []. check_query @p. Fail eq_elim p.
  revert w. expect_rules @p [@eq_dom_rect]. eq_elim p. exact base.
Defined.

(* No loop induction at a fixed pair of endpoints. *)
Example fixed_loop {A : Type} (x : A) (p : x = x) (P : (x = x) → Type)
  (w : P p) : P p.
Proof.
  expect_rules @p []. check_query @p. Fail eq_elim p.
  check_query @x. Fail eq_elim x.
  check_query @missing. Fail eq_elim missing. exact w.
Defined.

Section Sorts.
  Context {A : Type} (x y : A) (p : x = y).

  Example set_motive (P : ∏ z w : A, z = w → Type@{0})
    (b : ∏ z, P z z (refl z)) : P x y p.
  Proof.
    expect_rules @p [@eq_rect; @eq_dom_rect; @eq_rec]. Fail eq_elim p.
    elim p using @HoTTM.Foundation.Equality.eq_rec. exact b.
  Defined.

  Example prop_motive (P : ∏ z w : A, z = w → Prop)
    (b : ∏ z, P z z (refl z)) : P x y p.
  Proof.
    expect_rules @p [@eq_rect; @eq_dom_rect]. Fail eq_elim p.
    elim p using @HoTTM.Foundation.Equality.eq_rect. exact b.
  Defined.

  Example foreign_motive (P : ∏ z w : A, z = w → foreign_prop)
    (b : ∏ z, P z z (refl z)) : P x y p.
  Proof.
    expect_rules @p [@eq_rect; @eq_dom_rect; @eq_rec; @eq_ind]. Fail eq_elim p.
    elim p using @HoTTM.Foundation.Equality.eq_ind. exact b.
  Defined.
  Example strict_motive (P : ∏ z w : A, z = w → foreign_strict)
    (b : ∏ z, P z z (refl z)) : P x y p.
  Proof. expect_rules @p [@eq_sind]. check_query @p. eq_elim p. exact b. Defined.
End Sorts.

(* A shared evar in the conclusion remains open and can subsequently be
   assigned by the user. The local alias hides the hole after [change]. *)
Example shared_evar {A : Type} (x y : A) (p : x = y) : ∑ z : A, x = z.
Proof.
  refine '(@Sig.pair A (fun z => x = z) _ _). 1: Control.shelve ().
  cbn beta.
  lazy_match! goal with [ |- _ = ?z ] =>
    Control.assert_true (Constr.is_evar z);
    pose (alias := $z)
  end.
  assert (other : x = y).
  { expect_rules @p [@eq_rect; @eq_dom_rect]. check_query @p. Fail eq_elim p. exact p. }
  change (x = alias). check_query @p. Fail eq_elim p.
  let z := Option.get (Control.hyp_value @alias) in Control.assert_true (Constr.is_evar z).
  exact p.
Defined.

(* These proof terms admit exactly the two declared universe levels and
   no constraints between them. Neither declaration uses an eliminator. *)
Definition query_universes@{u v |}
  (A : Type@{u}) (x y : A) (p : @Equality.eq@{u} A x y)
  (P : ∏ z w : A, @Equality.eq@{u} A z w → Type@{v}) (w : P x y p) : P x y p.
Proof. check_query @p. Fail eq_elim p. exact w. Defined.

Definition query_based_universes@{u v |}
  (A : Type@{u}) (x y : A) (p : @Equality.eq@{u} A x y)
  (P : ∏ z : A, @Equality.eq@{u} A x z → Type@{v}) (w : P y p) : P y p.
Proof. expect_rules @p [@eq_dom_rect]. check_query @p. exact w. Defined.

Definition selected_based@{i m |} {A : Type@{i}} (x : A)
  (P : ∏ y : A, x = y → Type@{m}) (b : P x (refl x)) (y : A) (p : x = y) : P y p.
Proof. eq_elim p. exact b. Defined.

Example selected_based_beta {A : Type} (x : A) (P : ∏ y : A, x = y → Type)
  (b : P x (refl x)) : selected_based x P b x (refl x) = b := refl _.

(* Compare against the original two-endpoint induction even when p is stuck. *)
Example selected_based_open@{i m h | i <= h, m < h} {A : Type@{i}} (x : A)
  (P : ∏ y : A, x = y → Type@{m}) (b : P x (refl x)) (y : A) (p : x = y) :
  selected_based@{i m} x P b y p =
  eq_rect@{i h} A (fun a z q => ∏ R : (∏ t : A, a = t → Type@{m}), R a (refl a) → R z q)
    (fun a R => id (R a (refl a))) x y p P b := refl _.

Definition selected_rec@{i |} (A : Type@{i}) (P : ∏ x y : A, x = y → Type@{0})
  (b : ∏ x, P x x (refl x)) (x y : A) (p : x = y) : P x y p.
Proof. elim p using @Equality.eq_rec. exact b. Defined.

Example selected_rec_open@{i t |} (A : Type@{i}) (P : ∏ x y : A, x = y → Type@{0})
  (b : ∏ x, P x x (refl x)) (x y : A) (p : x = y) :
  @Equality.eq@{0} (P x y p) (selected_rec A P b x y p)
    (eq_rect@{i t} A P b x y p) := @refl@{0} _ _.

Section IndependentInstances.
  Universes lo hi. Constraint lo < hi.
  Context (A : Type@{lo}) (x y : A) (p : x = y)
          (B : Type@{hi}) (v w : B) (q : v = w).
  Context (P : ∏ z : A, x = z → Type@{hi}) (Q : ∏ z : B, v = z → Type@{lo}).

  Example independent_motives (b : P x (refl x)) (c : Q v (refl v)) :
    P y p × Q w q.
  Proof.
    refine '(@Sig.pair (P y p) (fun _ => Q w q) _ _).
    - eq_elim p. exact b.
    - eq_elim q. exact c.
  Defined.
End IndependentInstances.

(* Module aliases and Include denote the same kernel heads. A reducible
   wrapper and a different declaration with the same basename do not. *)
Module EqualityAlias := Equality.
Module EqualityCopy. Include Equality. End EqualityCopy.
Module OtherPaths.
  Inductive eq {A : Type} : A → A → Type := refl (x : A) : eq x x.
End OtherPaths.

Example alias_equality {A : Type} (x : A) : EqualityAlias.eq x x.
Proof. refl. Defined.
Example included_equality {A : Type} (x : A) : EqualityCopy.eq x x.
Proof. refl. Defined.
Example included_concat {A : Type} (x y z : A) (p : x = y) (q r : y = z)
  (h : q = r) : EqualityCopy.Eq.concat p q = EqualityCopy.Eq.concat p r.
Proof. cancel_concat. exact h. Defined.
Example different_equality {A : Type} (x : A) : OtherPaths.eq x x.
Proof. Fail refl. exact (OtherPaths.refl x). Defined.

Local Definition wrapped {A : Type} (x y : A) := x = y.
Example wrapper_equality {A : Type} (x : A) : wrapped x x.
Proof. Fail refl. exact (refl x). Defined.
