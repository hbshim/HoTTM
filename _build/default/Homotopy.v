Require Export HoTTM.Identity.

Definition homotopy {A: Type} {B: A → Type} (f g : (∏ (x:A), B x))
  := ∏ (x:A), ((f x) = (g x) :> (B x)).

Notation "f '∼' g" := (homotopy f g).
Notation "f '∼' g : A '→' B" := (@homotopy A B f g).

Theorem naturality_of_homotopy
  : ∏ {A B: Type} {f g: A → B} (H: f ∼ g) (x y: A) (p: x = y),
    (H x) · (ap g p) = (ap f p) · (H y).
(* Homotopy as a natural transformation between functions *)
Proof.
  intros A B f g H x y p. elim p. intros x₀.

  assert (L : (H x₀ · ap g (refl x₀)) = (H x₀)).
  simpl. exact ((eqru (H x₀))⁻¹).

  assert (R : (ap f (refl x₀) · H x₀ = (H x₀))).
  assert (R₀ : ap f (refl x₀) = refl (f x₀)).
  simpl. exact (refl (refl (f x₀))).
  assert (R₁ : (ap f (refl x₀) · H x₀) = (refl (f x₀)) · H x₀).
  exact (ap (fun X => (X · (H x₀))) R₀). clear R₀.
  assert (R₂ : (refl (f x₀) · H x₀) = (H x₀)).
  exact (eqlu(H x₀)).
  exact (R₁ · R₂).

  exact (L · R⁻¹).
Defined.

Theorem ap_homotopy
  : ∏ {A:Type} (f: A → A) (H: f ∼ (id A)) (x: A), (H (f x)) = (ap f (H x)).
(* HoTTBook 2.4.4 *)
Proof.
  intros A f H x.

  assert (H₀ : (H (f x)) · (ap (id A) (H x)) = (ap f (H x)) · (H x)).
  exact (naturality_of_homotopy H (f x) x (H x)).

  assert (H₁ : (H (f x)) · ap (id A) (H x) = (H (f x)) · H x).
  exact (ap (fun X => (H (f x) · X)) (apId (H x))).

  assert (H₂ : H (f x) · H x = ap f (H x) · H x).
  exact (H₁⁻¹ · H₀). clear H₀ H₁.

  assert (H₃ : H (f x) · H x · (H x) ⁻¹ = ap f (H x) · H x · (H x) ⁻¹).
  exact (ap (fun X => (X · (H x)⁻¹)) H₂). clear H₂.

  assert (H₄ : H (f x) · (H x · (H x) ⁻¹) = ap f (H x) · (H x · (H x) ⁻¹)).
  exact ((eqassoc (H (f x)) (H x) (H x)⁻¹) · (H₃) ·
           (eqassoc (ap f (H x)) (H x) ((H x) ⁻¹))⁻¹). clear H₃.

  assert (H₅ : (H (f x) = H (f x) · (H x · (H x) ⁻¹))
                 × (ap f (H x) · (H x · (H x) ⁻¹) = (ap f (H x)))).
  apply pair.

  assert (H₆ : H (f x) · (refl (f x)) = H (f x) · (H x · (H x) ⁻¹)).
  exact (ap (fun X => (H (f x) · X)) (eqrinv (H x))⁻¹).
  assert (H₇ : H (f x) = H (f x) · refl (f x)).
  exact (eqru (H (f x))).
  exact (H₇ · H₆).

  assert (H₈ : ap f (H x) · (H x · (H x) ⁻¹) = ap f (H x) · (refl (f x))).
  exact (ap (fun X => (ap f (H x) · X)) (eqrinv (H x))).
  assert (H₉ : ap f (H x) · refl (f x) = ap f (H x)).
  exact ((eqru (ap f (H x)))⁻¹).
  exact (H₈ · H₉).

  elim H₅; intros H₁₀ H₁₁; clear H₅.
  exact (H₁₀ · H₄ · H₁₁).
Defined.

Definition happly {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} : (f=g) → (f∼g).
  intro p; elim p. intro f0.
  unfold homotopy. intros x0. exact (refl (f0 x0)).
Defined.

Symbol funext : ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x}, (f ∼ g) → (f = g).

Definition isContr (A:Type) := ∑ (a:A), (fun (_:A) => a) ∼ (id A).

Section Coherence.

  Context {A B: Type} {f:A→B} {g:B→A}.

  Definition hlcoh (η: (id A) ∼ (g∘f))
    (* mnemonic: involves the function g on the left of (g∘f) *)
    := ∑ (ϵ:(f∘g)∼(id B)), ∏ (y:B), (ap g (ϵ y)) = (η (g y))⁻¹.

  Definition hrcoh (ϵ: (f∘g) ∼ (id B))
    (* mnemonic: involves the function r on the right of (g∘f) *)
    := ∑ (η:(id A)∼(g∘f)), ∏ (x:A), (ap f (η x)) = (ϵ (f x))⁻¹.

  Theorem hcohRecpr : ∏ (η: (id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)),
      (∏ (y:B), (ap g (ϵ y)) = (η (g y))⁻¹)
        → (∏ (x:A), (ap f (η x)) = (ϵ (f x))⁻¹).
  (* HoTT Book, Lem 4.2.2 "(ϵ,_) : hlcoh(η) ↔ (η,_) : hrcoh(ϵ)" *)
  Proof.
    intros η ϵ υ x.

    set (GL := (ap f (η x))).
    set (GR := (ϵ (f x))).

    pose (ηnat
          := (naturality_of_homotopy η x ((g∘f) x) (η x))).
    assert (ηnat₀ : GL · ap (f∘g∘f) (η x) = GL · (ap f (η ((g ∘ f) x)))).
    lhs (ap f (η x · ap (g ∘ f) (η x))).
    lhs (GL · (ap f (ap (g∘f) (η x)))).
    cancel.
    exact (apCompose (g∘f) f (η x)).
    lhs (ap f ((η x) · (ap (g ∘ f) (η x)))).
    exact ((apConcat f (η x) (ap (g ∘ f) (η x)))⁻¹).
    exact (refl (ap f (η x · ap (g ∘ f) (η x)))).
    rhs (ap f ((η x) · (η ((g ∘ f) x)))).
    exact ((apConcat f (η x) (η ((g ∘ f) x)))).
    apply (ap (ap f)).
    rhs (ap (id A) (η x) · η ((g ∘ f) x)).
    cancel. exact (apId (η x)). exact ηnat. clear ηnat.

    assert (ηnat₁ : GL · ap (f ∘ g ∘ f) (η x)
                    = GL · (ap (f∘g) (ϵ (f x))⁻¹)).
    cancel.
    rhs (ap f (η ((g∘f) x))).
    rhs (ap f (ap g (ϵ (f x)))⁻¹).
    lhs (ap f (ap g ((ϵ (f x))⁻¹))).
    apply (ap (ap f)).
    exact ((apInv g (ϵ (f x)))⁻¹).
    rhs (ap f (ap g ((ϵ (f x))⁻¹))).
    exact ((apCompose g f ((ϵ (f x))⁻¹))⁻¹).
    apply (ap (ap f)).
    exact (refl (ap g (ϵ (f x)) ⁻¹)).
    apply (ap (ap f)).
    apply inveq_to_eqinv.
    inverse.
    exact (υ (f x)).
    (* `Check (eqlcancel GL ηnat₀)` works but not with `exact` *)
    exact (@eqlcancel B B (f x) ((f∘g∘f) x) ((f∘g∘f∘g∘f) x)
             GL (ap (f ∘ g ∘ f) (η x)) (ap f (η ((g ∘ f) x))) ηnat₀).
    clear ηnat₀.
    assert (ηnat₂ : GL · ap (f∘g∘f) (η x) = GL · (ϵ ((f∘g∘f) x)) ⁻¹).
    lhs (GL · ap (f ∘ g) (ϵ (f x)) ⁻¹). exact ηnat₁.
    cancel.
    lhs ((ap (f ∘ g) (ϵ (f x)))⁻¹).
    exact (apInv (f∘g) (ϵ (f x))).
    apply inveq_to_eqinv.
    lhs (ap (f∘g) (ϵ (f x))).
    exact (eqinvolution (ap (f ∘ g) (ϵ (f x)))).
    exact ((ap_homotopy (f∘g) ϵ (f x))⁻¹).
    clear ηnat₁.

    assert (ηnat₃: (ap (f ∘ g ∘ f) (η x)) = ((ϵ ((f ∘ g ∘ f) x))⁻¹)).
    exact (@eqlcancel B B (f x) ((f∘g∘f) x) ((f∘g∘f∘g∘f) x)
             GL (ap (f ∘ g ∘ f) (η x)) ((ϵ ((f ∘ g ∘ f) x)) ⁻¹) ηnat₂).
    clear ηnat₂.

    pose (ϵnat := (naturality_of_homotopy ϵ (f x) ((f∘g∘f) x) (ap f (η x)))).
    change (ϵ (f x)) with GR in ϵnat.
    assert (ϵnat₀ : GR · GL = (ap (f∘g∘f) (η x)) · ϵ ((f∘g∘f) x)).
    lhs (GR · ap (id B) (ap f (η x))).
    cancel. exact ((apId (ap f (η x)))⁻¹).
    rhs (ap (f ∘ g) (ap f (η x)) · ϵ ((f ∘ g ∘ f) x)).
    cancel.
    exact ((apCompose f (f∘g) (η x))⁻¹).
    exact ϵnat. clear ϵnat.

    assert (ϵnat₁: GR · GL = (refl ((f∘g∘f) x))).
    rhs (ap (f ∘ g ∘ f) (η x) · ϵ ((f ∘ g ∘ f) x)).
    lhs (((ϵ ((f ∘ g ∘ f) x)) ⁻¹) · (ϵ ((f ∘ g ∘ f) x))).
    cancel. exact ηnat₃. clear ηnat₃.
    exact (eqlinv (ϵ ((f ∘ g ∘ f) x))).
    exact (ϵnat₀). clear ϵnat₀.

    apply (@eqlcancel B B ((f∘g∘f) x) (f x) ((f∘g∘f) x) GR GL (GR⁻¹)).
    rhs (refl ((f ∘ g ∘ f) x)).
    exact ((eqrinv GR)⁻¹).

    exact ϵnat₁.
  Defined.

End Coherence.

  Definition hunit {A B: Type} (f: A → B) (g: B → A) := ((id A) ∼ (g∘f)).
  Definition hcounit {A B: Type} (f: A → B) (g: B → A) := ((f∘g) ∼ (id B)).

  Definition hlinv {A B: Type} (f: A → B) := ∑ (g: B → A), (hunit f g).
  Definition hlinv_fun {A B: Type} (f: A → B)
    := (fun (G: hlinv f) => (pr₁ G)).
  Coercion hlinv_fun : hlinv >-> Funclass.

  Definition hrinv {A B: Type} (f: A → B) := ∑ (g: B → A), (hcounit f g).
  Definition hrinv_fun {A B: Type} (f: A → B)
    := (fun (G: hrinv f) => (pr₁ G)).
  Coercion hrinv_fun : hrinv >-> Funclass.

  Definition qhinv {A B: Type} (f: A → B)
    := ∑ (g: B → A), ((hunit f g) × (hcounit f g)).
  Definition qhinv_fun {A B: Type} (f: A → B) := (fun (G: qhinv f) => (pr₁ G)).
  Coercion qhinv_fun : qhinv >-> Funclass.

  Definition qhinv_to_hlinv {A B: Type} (f: A → B)
    := (fun (G: qhinv f) => (pair (pr₁ G) (pr₁ (pr₂ G))))
      : (qhinv f) → (hlinv f).
  Coercion qhinv_to_hlinv : qhinv >-> hlinv.

  Definition qhinv_to_hrinv {A B: Type} (f: A → B)
    := (fun (G: qhinv f) => (pair (pr₁ G) (pr₂ (pr₂ G))))
      : qhinv f → hrinv f.
  Coercion qhinv_to_hrinv : qhinv >-> hrinv.

  Definition hbiinv {A B: Type} (f: A → B)
    := (hlinv f) × (hrinv f).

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
  ((refl y) ·ₗ β) = (eqlu r) · β · (eqlu s) ⁻¹.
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

(********************)
(* SIGMA Identities equivalence *)
(********************)

Section SigmaIdentity.

  Context {A:Type} {B: A→ Type}.

  Theorem SIGMA_uniq : ∏ (s: ∑ (x:A), B x), s = pair (pr1 s) (pr2 s).
    (* Inductive `pair` is not judmental *)
    (* exact (refl {| pr1 := pr1 s; pr2 := pr2 s|}). *)
    intros s.
    elim s. intros x0 y0. cbv. simpl.
    exact (refl {| pr1 := x0; pr2 := y0 |}).
  Defined.

  Theorem SigId_to_IdSig : ∏ {w w': ∑ (x:A), (B x)},
    (w = w') → (∑ p : pr₁ w = pr₁ w', transport p (pr₂ w) = pr₂ w').
  Proof.
    intros w w' p.
    elim p. intros w₀.
    refine '(pair (refl (pr₁ w₀)) _).
    exact (refl (pr₂ w₀)).
  Defined.

  Theorem IdSig_to_SigId : ∏ {w w': ∑ (x:A), (B x)},
    (∑ p : pr₁ w = pr₁ w', transport p (pr₂ w) = pr₂ w') → (w = w').
  Proof.
    intros w w'.
    elim w'; elim w. simpl.
    intros w₁ w₂ w'₁ w'₂.
    intros H. elim H.
    intros p₁ p₂.
    revert p₂. clear H. revert w₂ w'₂.
    elim p₁. cbv.
    intros a b b' q.
    elim q.
    intro b''.
    apply refl.
  Defined.

  Goal ∏ {w w': ∑ (x:A), (B x)},
    @hunit (w = w') (∑ p : pr₁ w = pr₁ w', transport p (pr₂ w) = pr₂ w')
           SigId_to_IdSig IdSig_to_SigId.
  Proof.
    intros w w'.
    intro p. unfold compose. unfold id. elim p.
    intro w₀. elim w₀.
    intros a b.
    cbv.
    exact (refl (refl ((pair a b)))).
  Defined.

  Goal ∏ {w w': ∑ (x:A), (B x)},
    @hcounit (w = w') (∑ p : pr₁ w = pr₁ w', transport p (pr₂ w) = pr₂ w')
      SigId_to_IdSig IdSig_to_SigId.
    Proof.
      intros w w'.
      elim w. intros w₁ w₂.
      elim w'. intros w'₁ w'₂.
      unfold hcounit.

      unfold pr₁. unfold pr₂.
      intros W. unfold id. unfold compose.
      elim W.
      intros p₁.
      clear W. revert w₂ w'₂.
      elim p₁.
      cbv delta beta.           (* need for `elim p₂` *)
      intros a b b' p₂. elim p₂.
      intros b''.
      exact (refl (pair (refl a) (refl b''))).
    Defined.

End SigmaIdentity.
