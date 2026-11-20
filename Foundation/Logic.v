Require Import Corelib.Init.Ltac.
From Trocq Require Import Trocq.
Require Export HoTTM.Foundation.Equivalence HoTTM.Infra.Datatypes.
Require Import HoTTM.Infra.Trocq.Bridge.
Set Printing Universes.
About funext.
Print funext.
Print funext_weak.
(****************)
(* True / False *)
(****************)

Definition InitialMap (A:Type)
  (* ex Falso Quodlibet (the law of explosion) *)
  := (fun (false : 𝟘) => (Zero_rect (fun _ : 𝟘 => A) false)).

Ltac2 contradiction0 (p : constr option) :=
  match p with
  | None => apply InitialMap
  | Some p => exact (InitialMap _ $p)
  end.

Ltac2 Notation "contradiction" p(opt(constr)) :=
  contradiction0 p.

Definition TerminalMap (A:Type) := (fun (_:A) => (One.pt : 𝟙)) .

(*********)
(* hProp *)
(*********)

Definition hPropPred (A:Type) := ∏ (x y:A), x = y.

Class hProp : Type
  := { hprop :> Type;
       isProp : (hPropPred hprop)}.

Theorem SigOnPropToPi (P:hProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q. elim P.
  intros A iPA Q w. elim w.
  intros a qa x.
  exact (transport (iPA a x) qa).
Defined.

Theorem negProp : Type → hProp.
Proof.
  intros A. refine '{| hprop := (A→𝟘) |}.
  intros notA notA0.
  apply funext.
  intros a.
  contradiction (notA a).
Defined.

Notation "'¬' A" := (negProp A).

Definition and (A B:hProp) : hProp.
Proof.
  refine '{| hprop := A × B; isProp := _ |}.
  intros x. elim x. intros a b y. elim y. intros a' b'.
  exact (ap (λ z ↦ (z, b)) (@isProp A a a')
       · ap (λ z ↦ (a', z)) (@isProp B b b')).
Defined.

Theorem equiv_neg_coprod (A B:Type): ((A + B)→𝟘) ≃ ((A→𝟘) × (B→𝟘)).
Proof.
  apply iff_sigma_qinv_equiv.1.
  refine '(λ h ↦ (λ a ↦ h (inₗ a), λ b ↦ h (inᵣ b)), _).
  construct.
  - intros h s. elim s.
    + exact h.1.
    + exact h.2.
  - intros h. apply funext. intro s. elim s.
    + intros a. exact (refl (h (inₗ a))).
    + intros b. exact (refl (h (inᵣ b))).
  - intros h. elim h. intros na nb. exact (refl (na, nb)).
Defined.

Definition deMorgan_NegCoprod (A B:Type): ((A + B)→𝟘) = (A→𝟘) × (B→𝟘) :=
  ua (equiv_neg_coprod A B).

Definition DNeg {A:Type} : A → ((A→𝟘)→𝟘).
Proof. exact (fun a nota => (nota a)). Defined.

Definition TNegRed {A:Type} : (((A→𝟘)→𝟘)→𝟘) → (A→𝟘).
Proof. exact (fun nnna a => (nnna (DNeg a))). Defined.

Definition isDec : hProp → hProp.
Proof.
  intros A.
  refine '{| hprop := A + (¬ A) |}.
  intros [a | na] [b | nb].
  - exact (ap (fun x => inₗ x) (@isProp A a b)).
  - contradiction (nb a).
  - contradiction (na b).
  - exact (ap (fun x => inᵣ x) (@isProp (¬ A) na nb)).
Defined.

Definition hasDecEq (A:Type) (p:∏ (x y:A), (hPropPred (x=y))) :=
  ∏ (x y:A), isDec {| hprop := (x = y); isProp := (p x y) |}.

Definition LEM := ∏ (P:hProp), isDec P.
Definition DNE := ∏ (P:hProp), (¬ ¬ P) → P.

Theorem LEMtoDNE : LEM → DNE.
Proof.
  intros lem P. pose (decision := lem P).
  elim decision.
  - intros p _. exact p.
  - intros np nnp. exact (InitialMap P (nnp np)).
Defined.

Theorem LEMIsProp {A:Type} (PA:hPropPred A): hPropPred (A + (¬ A)).
Proof.
  exact (@isProp (isDec {| hprop := A; isProp := PA |})).
Defined.

Section DeMorganTransfer.
  Context (P:hProp).

  Local Definition not_decidable := ((P + (¬ P)) → 𝟘).
  Local Definition contradictory_negations := (¬ P) × (¬ ¬ P).

  Local Definition de_morgan_relation : Param44.Rel not_decidable contradictory_negations :=
    equiv_to_param (equiv_neg_coprod P (¬ P)).

  Local Definition contradiction_type := Zero.

  Local Definition empty_relation : Param04.Rel contradiction_type contradiction_type :=
    Fun.toParamSym (id contradiction_type).

  (* The arrow uses De Morgan on its domain and the identity on its codomain. *)
  Trocq Use de_morgan_relation empty_relation.
  Local Theorem not_not_decidable : not_decidable → contradiction_type.
  Proof.
    ltac1:(trocq to (contradictory_negations → contradiction_type)).
    exact (λ h ↦ h.2 h.1).
  Defined.
End DeMorganTransfer.

Definition DNEtoLEM : DNE → LEM :=
  λ dne P ↦ dne (isDec P) (not_not_decidable P).

Definition iff_lem_dne : LEM ↔ DNE := (LEMtoDNE, DNEtoLEM).

Definition Transposition {A B:Type} (f: A → B) (notB: ¬ B) (a: A)
  := (notB (f a)).

Definition ArrowIntro (A B:Type) (a: A)
  := (fun (_: B) => a).

Definition SCombinator {A B C: Type} (f : A → (B → C)) (g : A → B)
  := (fun (a:A) => ((f a) (g a))).

Definition NonContradiction (A:Type) (a: A) (nota: ¬ A) := (nota a).

Theorem ONEisProp : hPropPred 𝟙.
  intros x. elim x. intro y. elim y. exact (refl One.pt).
Defined.

Theorem ZEROisProp : hPropPred 𝟘.
  intros x. elim x.
Defined.

Definition InhabitanceIsNotZero (A:Type) (a:A) (false:𝟘)
  := (Zero_rect (fun (_:𝟘) => 𝟘) false).

Theorem TrueFalseDuality : (𝟘 ↔ ¬ 𝟙) × (¬ 𝟘 ↔ 𝟙).
  construct.
  - construct.
    + exact (InitialMap (¬ 𝟙)).
    + exact (fun (notone : (¬ 𝟙)) => (notone One.pt)).
  - construct.
    + exact (TerminalMap (¬ 𝟘)).
    + exact (InhabitanceIsNotZero 𝟙).
Defined.

Theorem DeMorgan_NegProd_CoprodNeg :
  ∏ (A B:Type) (PA:hPropPred A), isDec {| hprop := A; isProp := PA |} → ¬ (A × B) → (¬ A) + (¬ B).
Proof.
  intros A B PA LEMA H.
  elim (LEMA : A + ¬ A).
  - exact (fun (a:A) => (inᵣ (fun (b:B) => (H (Sig.pair a b))))).

  - exact (fun (nota: ¬ A) => (inₗ nota)).
Defined.

Theorem DeMorgan_CoprodNeg_NegProd : ∏ (A B: Type), (¬ A) + (¬ B) → ¬ (A × B).
Proof.
  intros A B H ab.
  elim H.
  - exact (DNeg (Sig.pr1 ab)).
  - exact (DNeg (Sig.pr2 ab)).
Defined.

Theorem NegSigma_PiNeg : ∏ (A:Type) (B: A → Type),
    ¬ (∑ (x:A), B x) → ∏ (x:A), ¬ (B x).
(* If there is no possible fiber, all fibers are impossible. *)
Proof.
  intros A B H0. intros x y. exact (H0 (Sig.pair x y)).
Defined.

Theorem NegPi_SigmaNeg : ∏ (A:Type) (B: A → Type),
    ∏ (PA:hPropPred A), isDec {| hprop := A; isProp := PA |}
    → ¬ (∏ (x:A), B x) → ∑ (x:A), ¬ (B x).
(* If not every fibers are possible, there is an impossible fiber. *)
Proof.
  intros A B PA decision h. elim decision.
  - intros a.
    exact (a, λ b ↦ h (λ x ↦ transport (PA a x) b)).
  - intros na.
    exact (InitialMap (∑ (x:A), ¬ (B x)) (h (λ x ↦ InitialMap (B x) (na x)))).
Defined.

Theorem PiNeg_NegSigma : ∏ (A:Type) (B: A → Type),
    (∏ (x:A), ¬ (B x)) → ¬ (∑ (x:A), B x).
(* If every fiber is impossible, a witnessed fiber is impossible. *)
Proof.
  intros A B H s.
  elim s.
  exact (fun (x:A) (b : B x) => (H x b)).
Defined.

Theorem SigmaNeg_NegPi : ∏ (A:Type) (B: A → Type),
    (∑ (x:A), ¬ (B x)) → ¬ (∏ (x:A), B x).
(* If there is an impossible fiber, not every fiber is possible. *)
Proof.
  intros A B s f.
  elim s.
  exact (fun (x:A) (notb : ¬ B x) => (notb (f x))).
Defined.

Section DependentQuantifiers.

  Context {A:Type}.
  Context {B: A → Type}.

  Section Distribution.
    Context {C: A → Type }.

    Goal (∏ (x:A), (B x) → (C x)) → ((∏ (x:A), (B x)) → (∏ (x:A), (C x))).
    Proof.
      intros fiber_map f. exact (λ x ↦ fiber_map x (f x)).
    Defined.

  End Distribution.

  Definition CurryDD {C: (∑ (x:A), (B x)) → Type} :
      (∏ (z: ∑ (x:A), B x), (C z)) → (∏ (x:A) (y: B x), C (Sig.pair x y)).
  Proof.
    intros f. exact (fun x y => (f (Sig.pair x y))).
  Defined.

  Definition UnCurryDD {C: (∑ (x:A), (B x)) → Type} :
    (∏ (x:A), ∏ (y: B x), C (Sig.pair x y)) → (∏ (z: ∑ (x:A), B x), (C z)).
  Proof.
    intros f z.
    elim z.
    exact (fun a b => f a b).
  Defined.

End DependentQuantifiers.

Section NonDependentQuantifiers.

  Context {A B:Type}.

  Section Currying.

    Context {C: A × B → Type}.

    Definition Curry : (∏ (z : A × B), (C z)) → (∏ (a:A) (b:B), C (Sig.pair a b)).
    Proof.
      intros f. exact (fun a b => (f (Sig.pair a b))).
    Defined.

    Definition UnCurry : (∏ (a:A) (b:B), C (Sig.pair a b)) → (∏ (z : A × B), (C z)).
    Proof.
      intros f z. elim z. exact (fun a b => (f a b)).
    Defined.

  End Currying.

End NonDependentQuantifiers.
