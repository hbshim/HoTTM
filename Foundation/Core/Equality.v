Require Export HoTTM.Foundation.BasicTypes.

Delimit Scope type_scope with eq.

Inductive eq {A : Type} : A → A → Type
  := | refl : ∏ (x:A), (@eq A x x).

Register eq   as trocq.paths.
Register refl as trocq.idpath.
Bind Scope type_scope with eq.

Notation "a '=' b :> A" := (@eq A a b).
Notation "a '=' b" := (eq a b).

Definition eqBased_rect  {A : Type} (a : A) (P : ∏ y:A, (a = y) → Type)
  (base : P a (refl a)) (y : A) (p : a = y) : P y p.
Proof.
  (* eq_rect A Q (_:∏ (x:A), (Q x x (refl x))) : ∏ (x y:A) (q:x=y), Q x y q
     the goal is `P y p` so we have to make this into `Q _ y p`:
     Check (λ a y p ↦ ∏ P : ∏ y0 : A, a = y0 → Type, P a (refl a) → P y p).
       : ∏ a y : A, a = y → Type *)
  revert base. revert P. elim p. exact (λ x P ↦ (id (P x (refl x)))).
Defined.

Register eqBased_rect as trocq.paths_ind.

Ltac2 reflexivity0 () :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [ |- ?a = ?a ] => exact (refl $a)
    end).

Ltac2 Notation "reflexivity" := reflexivity0 ().

Module Eq.
  Definition concat {A:Type} {x y z:A} : (x=y) → ((y=z) → (x=z)).
    intro p; elim p.  (* 1st induction: constructor case p = refl x0 *)
    intros x0.        (* Goal: (x0 = z) → (x0 = z) *)
    intro q; elim q.  (* 2nd induction: constructor case q = refl x1 *)
    intro x1.         (* Goal: (x1 = x1)  *)
    exact (refl x1).
  Defined.
  Register concat as trocq.concat.

  Local Notation "p '·' q" := (concat p q).

  Definition assoc {A:Type}{x y z w:A}:∏(p:x=y)(q:y=z)(r:z=w), p·(q·r)=(p·q)·r.
    intro p; elim p; intro x0.
    intro q; elim q; intro x1.
    intro r; elim r; intro x2.
    cbv. exact (refl (refl x2)).
  Defined.

  Definition inv {A:Type} {x y : A} (p : x = y) : (y = x).
    elim p. exact (fun x0 => (refl x0)).
  Defined.

  Register Eq.inv as trocq.inverse.

  Local Notation "p '⁻¹'" := (inv p%_eq).

  Definition linv {A:Type} {x y:A} (p : x = y) : ((p⁻¹)·p) = (refl y).
    elim p; intro y0; cbv; exact (refl (refl y0)).
  Defined.

  Definition rinv {A:Type} {x y:A} (p : x = y) : (p·(p⁻¹)) = (refl x).
    elim p; intro x0; cbv; exact (refl (refl x0)).
  Defined.

  Definition counit {A:Type} {x y:A} (p : x = y) : p = (p · (refl y)).
    elim p; intro x0. cbv. exact (refl (refl x0)).
  Defined.

  Definition unit {A:Type} {x y:A} (p : x = y) : ((refl x) · p) = p.
    elim p; intro x0; cbv; exact (refl (refl x0)).
  Defined.

  Definition invol {A:Type} {x y:A} (p : x = y) : (p⁻¹)⁻¹%_eq = p.
    elim p; intro x0; cbv; exact (refl (refl x0)).
  Defined.

  Theorem lcancel {A:Type} {x y z:A} (p:x=y) {q r:y=z}:
    (p · q = p · r) → (q = r).
  Proof.
    revert q r. elim p. intros x0 q0 r0 α0.
    exact ((unit q0)⁻¹ · α0 · (unit r0)).
  Defined.

  Theorem rcancel {A:Type} {x y z:A} {p q:x=y} (r:y=z):
    (p · r = q · r) → (p = q).
  Proof.
    revert p q. elim r. intros x0 p0 q0 β0.
    exact ((counit p0) · β0 · (counit q0)⁻¹).
  Defined.

  Theorem div {A:Type} {x y z:A} {p:x=y} {q:y=z} {r:x=z}:
    p · q = r → q = p⁻¹ · r.
  Proof.
    revert q r. elim p. intros x0 q0 r0 α0.
    apply inv. change ((refl x0)·r0=q0).
    assert (α1: (refl x0)·r0 = r0). exact (unit r0).
    assert (α2 : (refl x0)·q0 = q0). exact (unit q0).
    exact (α1·(α0 ⁻¹)·α2).
  Defined.

  Theorem codiv {A:Type} {x y z:A} {p:x=z} {q:x=y} {r: y=z}:
    p = q·r → p·r⁻¹ = q.
  Proof.
    revert p q. elim r. intros x0 p0 q0 α0.
    apply inv. change (q0=p0·(refl x0)).
    assert (α1: (q0 = q0·(refl x0))). exact (counit q0).
    assert (α2: (p0 = p0·(refl x0))). exact (counit p0).
    exact (α1·(α0⁻¹)·α2).
  Defined.
End Eq.

Module EqNotations.
  Notation "p '·' q" := (Eq.concat p q): type_scope.
  Notation "p '⁻¹'" := (Eq.inv p%_eq): type_scope.

  Ltac2 lhs0 (m : constr) :=
    lazy_match! goal with
    | [ |- ?a = ?b ] =>
        first [
            change ($m = $b)
          | refine '((_: $a = $m) · (_: $m = $b))
          ]
    end.
  Ltac2 Notation "lhs" m(constr) := lhs0 m.

  Ltac2 rhs0 (m : constr) :=
    lazy_match! goal with
    | [ |- ?a = ?b ] =>
        first [
            change ($a = $m)
          | (refine '((_: $a = $m) · (_: $m = $b));
             Control.cycle 1)
          ]
    end.
  Ltac2 Notation "rhs" m(constr) := rhs0 m.

  Ltac2 inverse0 () :=
  lazy_match! goal with
  | [ |- ?a = ?b ] =>
       refine '(Eq.inv (_: $b = $a))
  end.

Ltac2 Notation "inverse" := inverse0 ().
End EqNotations.
Export EqNotations.

Theorem inveq_to_eqinv {A:Type} {x y:A} {p: x = y} {q : y = x}:
  (p ⁻¹ = q) → (p = q⁻¹).
Proof.
  revert q. elim p.
  intros x0 p0.
  change ( ((refl x0) = p0) → ((refl x0) ⁻¹ = p0 ⁻¹) ).
  intros α0. elim α0.
  exact (fun p => (refl (p ⁻¹))).
Defined.

Theorem inveqinv_to_eq {A:Type} {x y:A} {p q: x=y}: (p⁻¹ = q⁻¹) → (p = q).
Proof.
  intro αinv.
  rhs ((q⁻¹)⁻¹). exact (Eq.invol q).
  apply inveq_to_eqinv. exact αinv.
Defined.

Definition transport {A:Type} {B : A → Type} {x y : A} : (x = y) → (B x → B y).
  intro p; elim p; intro x0.
  exact (id (B x0)).
Defined.

(********************)
(* Non-dependent ap *)
(********************)

Definition ap {A B : Type} (f : A → B) {x y : A}
  : (x = y) → ((f x) = (f y) :> B).
  intro p; elim p; intro x0.
  exact (refl (f x0)).
Defined.

Register ap as trocq.ap.

Theorem apId {A:Type} {x y:A} (p: x = y) : (ap (id A) p) = p.
Proof.
  elim p. intros x0. cbv. exact (refl (refl x0)).
Defined.

Definition apCompose {A B C: Type} (f: A→B) (g: B→C) {x y:A} (p: x=y):
  (ap (g∘f)) p = ((ap g) ∘ (ap f)) p.
Proof.
  elim p. intros x0. cbv. exact (refl (refl (g (f x0)))).
Defined.

Theorem apConcat {A B:Type} (f: A→B) {x y z:A} (p:x=y) (q:y=z):
  ap f (p·q) = (ap f p)·(ap f q).
Proof.
  revert z q. elim p.
  intros x0 z q. elim q. intros x₁.
  cbv. exact (refl (refl (f x₁))).
Defined.

Ltac2 cancel0 () :=
  lazy_match! goal with
  | [ |- ?a · ?b = ?a · ?c ] =>
      first [
          exact (refl ($a · $b))
        | refine '(ap (fun X => $a · X) (_ : $b = $c))]
  | [ |- ?a · ?b = ?c · ?b ] =>
      first [
          exact (refl ($a · $b))
        | refine '(ap (fun X => X · $b) (_ : $a = $c))
        ]
  end.
Ltac2 Notation "cancel" := cancel0 ().

Definition apInv {A B:Type} (f:A→B) {x y:A} (p: x = y):
  (ap f (p⁻¹))=(ap f (p))⁻¹.
Proof.
  elim p. intros x0. cbv. exact (refl (refl (f x0))).
Defined.

(****************)
(* Dependent ap *)
(****************)

Definition apd {A : Type} {B : A → Type} (f : ∏ (x : A), B x) {x y : A}
  : ∏ (p : x = y), ((transport p) (f x)) = (f y) :> (B y).
  intro p; elim p; intro x0.
  cbv.
  exact (refl (f x0)).
Defined.
