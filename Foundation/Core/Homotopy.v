Require Export HoTTM.Foundation.Equality.

Delimit Scope function_scope with hmtp.

Ltac2 construct0 () := unshelve econstructor.
Ltac2 Notation "construct" := construct0 ().

Definition homotopy {A: Type} {B: A → Type} (f g : (∏ (x:A), B x))
  := ∏ (x:A), ((f x) = (g x) :> (B x)).

Bind Scope function_scope with homotopy.

Arguments homotopy {_ _} f g.

Notation "f '∼' g" := (homotopy f g) : function_scope.
(* Notation "f '∼' g : A '→' B" := (@homotopy A (λ (_:A) ↦ B) f g) : function_scope. *)

(* naturality_of_homotopy *)
Theorem naturality  {A B:Type} {f g:A→B} (H:f∼g) {x y:A} (p:x=y)
  : (ap f p) · (H y) = (H x) · (ap g p).
Proof.
  elim p. clear x y p. intros x.
  change ((refl (f x))· (H x) = (H x)·(refl (g x))).
  rhs (H x).
  exact (Eq.counit (H x)).
  exact (Eq.unit (H x)).
Defined.

Definition inv {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} :=
  (λ H x ↦ (H x)⁻¹) : (f∼g) → (g∼f).

Local Notation "H '⁻¹'" := (inv H%_hmtp) : function_scope.

Definition unit {A B: Type} (f: A → B) (g: B → A) := ((id A) ∼ (g∘f)).
Definition counit {A B: Type} (f: A → B) (g: B → A) := ((f∘g) ∼ (id B)).

Inductive LeftInverse {A B: Type} (f: A → B) := {
    linv :> B → A;
    islinv : @unit A B f linv
  }.
Arguments linv {A B} f {_}.

Inductive RightInverse {A B: Type} (f: A → B) := {
    rinv :> B → A;
    isrinv : @counit A B f rinv
  }.
Arguments rinv {A B} f {_}.

(* Definition linv {A B: Type} (f: A → B) := ∑ (g: B → A), (unit f g). *)
(* Definition linv_fun {A B: Type} (f: A → B) := (λ (G: linv f) ↦ (G.1)). *)
(* Coercion linv_fun : linv >-> Funclass. *)

(* Definition rinv {A B: Type} (f: A → B) := ∑ (g: B → A), (counit f g). *)
(* Definition rinv_fun {A B: Type} (f: A → B) := (λ (G: rinv f) ↦ (G.1)). *)
(* Coercion rinv_fun : rinv >-> Funclass. *)

Inductive QuasiInverse {A B: Type} (f: A → B) := {
    qinv :> B → A;
    islqinv : @unit A B f qinv;
    isrqinv : @counit A B f qinv;
  }.
Arguments qinv {A B} f {_}.

(* Definition qinv {A B: Type} (f: A → B) := *)
(*   ∑ (g: B → A), ((unit f g)×(counit f g)). *)
(* Definition qinv_fun {A B: Type} (f: A → B) := (λ (G: qinv f) ↦ (G.1)). *)
(* Coercion qinv_fun : qinv >-> Funclass. *)

Definition qinv_to_linv {A B: Type} (f: A → B) (g: QuasiInverse f):=
  {| linv := g; islinv := islqinv f g |} : (LeftInverse f).

Definition qinv_to_rinv {A B: Type} (f: A → B) (g: QuasiInverse f):=
  {| rinv := g; isrinv := isrqinv f g |} : (RightInverse f).

Inductive BiInverse {A B: Type} (f: A → B) := {
    lbiinv : LeftInverse f;
    rbiinv : RightInverse f;
  }.
(* Definition biinv {A B: Type} (f: A → B) := (linv f) × (rinv f). *)

Theorem iff_qinv_biinv {A B:Type} (f:A→B):(QuasiInverse f)↔(BiInverse f).
Proof.
  refine '(_, _).
  - intros g.
    exact {| lbiinv := {| linv := g; islinv := islqinv f g |};
            rbiinv := {| rinv := g; isrinv := isrqinv f g|} |}.
  - hnf. intros biinv.
    pose (g := (lbiinv f biinv)).
    pose (η := (islinv f (lbiinv f biinv))).
    pose (h := (rbiinv f biinv)).
    pose (ϵ := (isrinv f (rbiinv f biinv))).
    pose (γ := (λ (y:B) ↦ (ap g (ϵ y)) ⁻¹·(η (h y))⁻¹): g ∼ h).
    exact {| qinv := g;
            islqinv := η;
            isrqinv := (λ y ↦ (ap f (γ y)) · (ϵ y)) |}.
Defined.

Theorem apHmtp {A:Type} (f: A → A) (H: f ∼ (id A)) (x: A):
  (ap f (H x)) =(H (f x)).
(* HoTTBook 2.4.4 *)  (* ap_homotopy *)
Proof.
  apply (Eq.rcancel (H x)).
  rhs (H (f x)·ap (id A) (H x)). cancel. exact (apId (H x)).
  exact (naturality H (H x)).
Defined.

Section HomotopyCoherence.
  Context {A B: Type} {f:A→B} {g:B→A}.

  Inductive RightCoherence (ϵ: (f∘g) ∼ (id B)) := {
      (* mnemonic: involves the function f on the right of (g∘f) *)
      rcoh : (id A)∼(g∘f);
      isrcoh: ∏ (x:A), (ap f (rcoh x)) = (ϵ (f x))⁻¹;
    }.

  Inductive LeftCoherence (η: (id A) ∼ (g∘f)) := {
      (* mnemonic: involves the function g on the left of (g∘f) *)
      lcoh : (f∘g)∼(id B);
      islcoh: ∏ (y:B), (ap g (lcoh y)) = (η (g y))⁻¹
    }.

  Theorem lcoh_to_rcoh (η: (id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)):
    (∏ (y:B), ap g (ϵ y) = (η (g y))⁻¹)→(∏ (x:A), ap f (η x) = (ϵ (f x))⁻¹).
  (* HoTT Book, Lem 4.2.2 "(ϵ,_) : lcoh(η) ↔ (η,_) : rcoh(ϵ)" *)
  Proof.
    intros υ x.

    (* naturality of η, followed by cancellation. *)
    assert (ηnat: (η x)·(η ((g∘f) x)) = (η x)·(ap (g∘f) (η x))).
    {
      exact (((ap (λ q ↦ q·(η ((g∘f) x))) (apId (η x)))⁻¹)
               ·(naturality η (η x))).
    }
    assert (ηself: (ap (g∘f) (η x)) = (η ((g∘f) x))).
    {
      exact ((Eq.lcancel (η x) ηnat)⁻¹).
    }

    (* Express η at g(f x) using the given left coherence. *)
    assert (ηcoh: (η ((g∘f) x)) = (ap g (ϵ (f x)))⁻¹).
    {
      exact (( (ap (λ q ↦ Eq.inv q) (υ (f x)))·(Eq.invol (η ((g∘f) x))) )⁻¹).
    }

    (* Apply f and use the self-naturality of ϵ. *)
    assert (triangle: (ap (f∘g) (ap f (η x))) = ((ϵ ((f∘g) (f x)))⁻¹)).
    {
      exact (
          (apCompose f (f∘g) (η x))⁻¹
            · apCompose (g∘f) f (η x)
            · ap (ap f) ηself
            · ap (ap f) ηcoh
            · apInv f (ap g (ϵ (f x)))
            · ap (λ q ↦ Eq.inv q) ((apCompose g f (ϵ (f x)))⁻¹)
            · ap (λ q ↦ Eq.inv q) (apHmtp (f∘g) ϵ (f x))).
    }

    (* Naturality of ϵ turns this into an inverse equation. *)
    assert (invEq: (ϵ (f x))·(ap f (η x)) = (refl ((f∘g) (f x)))).
    {
      exact (
          ap (λ q ↦ ϵ (f x) · q) ((apId (ap f (η x)))⁻¹)
            · (naturality ϵ (ap f (η x)))⁻¹
            · ap (λ q ↦ q · (ϵ ((f∘g) (f x)))) triangle
            · Eq.linv (ϵ ((f∘g) (f x)))).
    }

    exact (Eq.lcancel (ϵ (f x)) (invEq·(Eq.rinv (ϵ (f x)))⁻¹)).
  Defined.
End HomotopyCoherence.

Theorem cohRecpr {A B: Type} {f:A→B} {g:B→A}
  (η : (id A) ∼ (g∘f)) (ϵ : (f∘g) ∼ (id B)):
  (∏ (y:B), (ap g (ϵ y))=(η (g y))⁻¹) ↔ (∏ (x:A), (ap f (η x))=(ϵ (f x))⁻¹).
Proof.
  refine '(_, _).
  - exact (lcoh_to_rcoh η ϵ).
  - intro ρ.

    assert (υ: ∏ (x:A), (ap f ((η x)⁻¹)) = ((ϵ (f x))⁻¹)⁻¹).
    {
      exact (λ x ↦ (apInv f (η x) · ap (λ q ↦ Eq.inv q) (ρ x))).
    }

    pose (σ := @lcoh_to_rcoh B A g f (inv ϵ) (inv η) υ).

    intro y. apply inveqinv_to_eq.
    exact (((apInv g (ϵ y))⁻¹) · (σ y)).
Defined.

Definition leftToRightCoherence {A B:Type} {f:A→B} {g:B→A}
  {η : (id A) ∼ (g∘f)} (c : LeftCoherence η)
  : (RightCoherence (lcoh η c)) :=
  {| rcoh := η; isrcoh := (lcoh_to_rcoh η (lcoh η c) (islcoh η c)) |}.

Definition rightToLeftCoherence {A B:Type} {f:A→B} {g:B→A}
  {ϵ : (f∘g) ∼ (id B)} (c : RightCoherence ϵ)
  : (LeftCoherence (rcoh ϵ c)) :=
  {| lcoh := ϵ; islcoh := (cohRecpr (rcoh ϵ c) ϵ).2 (isrcoh ϵ c) |}.


(* Definition ishae  := *)
  (*   ∑ (g: B → A) (η:(id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)), *)
  (*     (isrcoh η ϵ). *)

Inductive HalfAdjointEquivalence {A B: Type} (f: A → B) := {
    haeinv:> B → A;
    ishae_rinv: (f∘haeinv)∼(id B);
    ishae_rcoh: (RightCoherence ishae_rinv);
  }.

(* qinv_to_ishae *)
Definition qinv_to_hae {A B:Type} (f:A→B):
  (QuasiInverse f) → (HalfAdjointEquivalence f).
Proof.
  intros H. elim H. intros g η ϵ.

  pose (ϵ' :=
    (λ (y:B) ↦
      (ϵ ((f∘g) y))⁻¹
      · ap f ((η (g y))⁻¹)
      · ϵ y)).

  refine '{|
    haeinv := g;
    ishae_rinv := ϵ';
    ishae_rcoh := {|
      rcoh := η;
      isrcoh := _
    |}
  |}.
  intro x.

  pose (a := ap f ((η x)⁻¹)).
  pose (b := ϵ (f x)).
  pose (c := ϵ ((f∘g) (f x))).
  pose (d := ap f ((η ((g∘f) x))⁻¹)).

  (* Self-naturality of the inverse homotopy of η. *)
  assert (Hself : ap (f∘g) a = d).
  {
    exact (
      (apCompose f (f∘g) ((η x)⁻¹))⁻¹
      · apCompose (g∘f) f ((η x)⁻¹)
      · ap (ap f)
          (apHmtp (g∘f) (λ z ↦ (η z)⁻¹) x)).
  }

  (* Naturality of ϵ, in your updated direction. *)
  assert (Hnat : d · b = c · a).
  {
    exact (
      ap (λ q ↦ q · b) (Hself⁻¹)
      · naturality ϵ a
      · ap (λ q ↦ c · q) (apId a)).
  }

  (* (ϵ' (f x)) = ((c⁻¹ · d) · b) = (c⁻¹ · (c · a)) = a. *)
  assert (Hcorrected : ϵ' (f x) = a).
  {
    exact (
      (Eq.assoc (c⁻¹) d b)⁻¹
      · ap (λ q ↦ (c⁻¹) · q) Hnat
      · Eq.assoc (c⁻¹) c a
      · ap (λ q ↦ q · a) (Eq.linv c)
      · Eq.unit a).
  }

  (* ap f (η x) = (ϵ' (f x))⁻¹. *)
  apply inveq_to_eqinv.
  exact ((apInv f (η x))⁻¹ · Hcorrected⁻¹).
Defined.

  (* Export (coercions) Homotopy. *)

Notation "H '⁻¹'" := (inv H%_hmtp) : function_scope.

Definition happly {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} : (f=g) → (f∼g).
  intro p; elim p. clear f g p. intro f. exact (λ x ↦ (refl (f x))).
Defined.

(* Axiom funext : ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x}, (f ∼ g) → (f = g). *)

Definition contraction (A:Type) (a:A) := ((λ (_:A) ↦ a) ∼ (id A)).

Inductive Contr :=
  { contr: Type;
    contr_base: contr;
    iscontr: (contraction contr contr_base) }.
(* `contr:>Type` does not automatically coerce `Contr >-> Sortclass` *)
Coercion contr: Contr >-> Sortclass.

(****************)
(* 2-equalities *)
(****************)

Definition lwhisker {A:Type} {x y z:A} (p:x=y) {r s:y=z} (β:r=s): (p·r) = (p·s)
  (* Alternatively, double induction on p and β gives a propositionally
     equal construction, but computes only when both are reflexivity:
     ```intro p; elim p; intros x0. intros r0 s0.
        intro β0; elim β0; intro t0. exact (refl (refl x0 · t0)).```
     Using ap preserves arbitrary p and computes whenever β is reflexivity
     and whiskering is more transparently described as the action of
     concatenation with a fixed 1-path on a 2-path.
   *)
  := (ap (fun r0 => (p · r0)) β).

Notation "p '·ₗ' β" := (lwhisker p β).

Theorem lwhisker_to_concat : ∏ (A:Type) (y z:A) (r s : y = z) (β : r = s),
    ((refl y) ·ₗ β) = (Eq.unit r) · β · (Eq.unit s) ⁻¹.
  intros A y z r s.
  intro β; elim β; intro r0.
  elim r0.
  cbv. intro y0. exact (refl (refl (refl y0))).
Defined.

Definition rwhisker {A:Type} {x y z:A} {p q:x=y} (α:p=q) (r:y=z): (p·r) = (q·r)
  := (ap (fun p0 => p0 · r) α).

Notation "α '·ᵣ' r" := (rwhisker α r).

Definition hz2concat : ∏ {A:Type} {x y z:A} {p q:x=y} {r s: y = z},
    (p = q) → (r = s) → (p · r) = (q · s).
  intros A x y z p q r s.
  intros α. elim α. intros p0.
  intros β.
  exact (ap (fun t => p0 · t) β).
Defined.

Notation "α '·₂' β" := (hz2concat α β).

Theorem hz2concatByWhiskering
  : ∏ {A:Type} {x y z:A} {p q:x=y} {r s: y = z}
      (α : p = q) (β : r = s), α ·₂ β = (α ·ᵣ r) · (q ·ₗ β).
  intros A x y z p q r s.
  intros α. elim α. intro r0.
  intros β. elim β. simpl.
  intros r1. exact (refl (refl (r0 · r1))).
Defined.

(***********************)
(* (*****************) *)
(* (* FIX for LTAC2 *) *)
(* (*****************) *)
(***********************)

(* Goal ∏ (A:Type) (x:A) (α β: (refl x) = (refl x)), α ·₂ β = α · β. *)
(* Proof. *)
(*   intros. *)
(*   assert (T0 : α ·₂ β = (α ·ᵣ (refl x)) · ((refl x) ·ₗ β)). *)
(*   exact (hz2concatByWhiskering α β). *)
(*   assert (T1 : α ·ᵣ refl x · refl x ·ₗ β = α · β). shelve. *)
(*   exact (T0 · T1). *)
(*   Unshelve. *)
(*   set (t0 := (α ·ᵣ refl x)). *)
(*   set (t1 := (refl x ·ₗ β)). *)
(*   set (u0 := (eqru (refl x))⁻¹ · α · (eqru (refl x))). *)
(*   set (u1 := (eqlu(refl x))⁻¹ · β · (eqlu(refl x))). *)
(*   assert (L01 : t0 = u0). shelve. *)
(*   assert (L02 : t1 = u1). shelve. *)
(*   assert (L03 : (t0 · t1) = (u0 · u1)). *)
(*   exact (L01 ·₂ L02). *)
(*   shelve. *)

(*   Unshelve. *)

(*   unfold t0; unfold u0. *)
(*   elim α. intro r0. elim r0. *)
(*   intro x0. cbv. exact (refl (refl (refl x0))). *)

(*   unfold t1; unfold u1. *)
(*   elim β. intro s0. elim s0. *)
(*   intro x1. cbv. exact (refl (refl (refl x1))). *)

(*   assert (L04 : u0 · u1 = α · β). shelve. *)
(*   exact (L03 · L04). Unshelve. *)
(*   clear T0 t0 t1 L01 L02 L03. *)

(*   assert (L0 : u0 = α). *)
(*   unfold u0. unfold ru. cbv. elim α. intro p1. exact (refl (refl p1)). *)

(*   assert (L1 : u1 = β). *)
(*   unfold u1. unfold eqlu. cbv. elim β. intro p2. exact (refl (refl p2)). *)

(*   exact (L0 ·₂ L1). *)
(* Defined. *)

(* Axiom FunctionExtensionality : ∏ {A:Type} {B: A → Type} (f g: ∏ (x:A), B x), *)
(*     HomotopyInversePair (@happly A B f g) (@funext A B f g). *)

(**************)
(* Truncation *)
(**************)

Inductive trunc_index : Type :=
| minus_two : trunc_index
| trunc_index_S : trunc_index → trunc_index.

(* Inductive isTrunc (A: Type) : trunc_index → Type := *)
(* | base_trunc : (isContr A) → (isTrunc A minus_two) *)
(* | trunc_S : ∏ (n: trunc_index), (∏ (x y:A), isTrunc (x = y) n) *)
(*                                  → isTrunc A (trunc_index_S n). *)
