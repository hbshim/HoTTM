Require Export HoTTM.ITT.

Inductive eq {A : Type} : A → A → Type
  := | refl : ∏ (x:A), (@eq A x x).

Notation "a '=' b :> A" := (@eq A a b).
Notation "a '=' b" := (eq a b).

Ltac2 reflexivity0 () :=
  Control.enter (fun () =>
    lazy_match! goal with
    | [ |- ?a = ?a ] => exact (refl $a)
    end).

Ltac2 Notation "reflexivity" := reflexivity0 ().

Definition eqconcat {A : Type} {x y z : A} : (x = y) → ((y = z) → (x = z)).
  intro p; elim p.  (* 1st induction: constructor case p = refl x0 *)
  intros x0.        (* Goal: (x0 = z) → (x0 = z) *)
  intro q; elim q.  (* 2nd induction: constructor case q = refl x1 *)
  intro x1.         (* Goal: (x1 = x1)  *)
  exact (refl x1).
Defined.

Notation "p '·' q" := (eqconcat p q).

Ltac2 lhs0 (m : constr) :=
  lazy_match! goal with
  | [ |- ?a = ?b ] =>
      first [
          change ($m = $a)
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

Definition eqassoc {A:Type}{x y z w:A}:∏(p:x=y)(q:y=z)(r:z=w), p·(q·r)=(p·q)·r.
  intro p; elim p; intro x0.
  intro q; elim q; intro x1.
  intro r; elim r; intro x2.
  cbv. exact (refl (refl x2)).
Defined.

Definition eqinv {A:Type} {x y : A} (p : x = y) : (y = x).
  elim p. exact (fun x0 => (refl x0)).
Defined.

Notation "p '⁻¹'" := (eqinv p).

Ltac2 inverse0 () :=
  lazy_match! goal with
  | [ |- ?a = ?b ] =>
       refine '((_: $b = $a) ⁻¹)
  end.

Ltac2 Notation "inverse" := inverse0 ().

Definition eqlinv {A:Type} {x y:A} (p : x = y) : ((p⁻¹)·p) = (refl y).
  elim p; intro y0; cbv; exact (refl (refl y0)).
Defined.

Definition eqrinv {A:Type} {x y:A} (p : x = y) : (p·(p⁻¹)) = (refl x).
  elim p; intro x0; cbv; exact (refl (refl x0)).
Defined.

Definition eqru {A:Type} {x y:A} (p : x = y) : p = (p · (refl y)).
  elim p; intro x0. cbv. exact (refl (refl x0)).
Defined.

Definition eqlu {A:Type} {x y:A} (p : x = y) : ((refl x) · p) = p.
  elim p; intro x0; cbv; exact (refl (refl x0)).
Defined.

Definition eqinvolution {A:Type} {x y:A} (p : x = y) : (p⁻¹)⁻¹ = p.
  elim p; intro x0; cbv; exact (refl (refl x0)).
Defined.

Theorem eqlcancel {A B:Type} {x y z:A} (p:x=y) {q r:y=z}:
  (p · q = p · r) → (q = r).
Proof.
  revert q r. elim p. intros x₀ q₀ r₀ α₀.
  exact ((eqlu q₀)⁻¹ · α₀ · (eqlu r₀)).
Defined.

Theorem eqrcancel {A B:Type} {x y z:A} {p q:x=y} (r:y=z):
  (p · r = q · r) → (p = q).
Proof.
  revert p q. elim r. intros x₀ p₀ q₀ β₀.
  exact ((eqru p₀) · β₀ · (eqru q₀)⁻¹).
Defined.

Theorem inveq_to_eqinv {A:Type} {x y:A} {p: x = y} {q : y = x}:
  (p ⁻¹ = q) → (p = q⁻¹).
Proof.
  revert q. elim p.
  intros x₀ p₀.
  change ( ((refl x₀) = p₀) → ((refl x₀) ⁻¹ = p₀ ⁻¹) ).
  intros α₀. elim α₀.
  exact (fun p => (refl (p ⁻¹))).
Defined.

Theorem inveqinv_to_eq {A:Type} {x y:A} {p q: x=y}: (p⁻¹ = q⁻¹) → (p = q).
Proof.
  intro αinv.
  rhs ((q⁻¹)⁻¹). exact (eqinvolution q).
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

Theorem apId {A:Type} {x y:A} (p: x = y) : (ap (id A) p) = p.
Proof.
  elim p. intros x₀. cbv. exact (refl (refl x₀)).
Defined.

Definition apCompose {A B C: Type} (f: A→B) (g: B→C) {x y:A} (p: x=y):
  (ap (g∘f)) p = ((ap g) ∘ (ap f)) p.
Proof.
  elim p. intros x₀. cbv. exact (refl (refl (g (f x₀)))).
Defined.

Theorem apConcat {A B:Type} (f: A→B) {x y z:A} (p:x=y) (q:y=z):
  ap f (p·q) = (ap f p)·(ap f q).
Proof.
  revert z q. elim p.
  intros x₀ z q. elim q. intros x₁.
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
  elim p. intros x₀. cbv. exact (refl (refl (f x₀))).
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
