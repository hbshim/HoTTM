Require Export HoTTM.Homotopy.

Section HomotopyEquivalence.

  Context {A B: Type}.
  Context (f: A → B).

  Theorem qhinv_to_hbiinv : (qhinv f) → (hbiinv f).
  Proof.
    unfold qhinv. intro H₀.
    elim H₀. intros g H. elim H. intros η ϵ; clear H.

    unfold hbiinv.
    apply pair.
    - unfold hlinv. exact (pair g η).
    - unfold hrinv. exact (pair g ϵ).
  Defined.

  Theorem hbiinv_to_qhinv : (hbiinv f) → (qhinv f).
  Proof.
    unfold hbiinv. intro Hbi; elim Hbi; clear Hbi.
    intros G; elim G. intros g η; clear G.
    intros H; elim H; intros h ϵ; clear H.

    unfold qhinv.

    assert (γ : g ∼ h).
    unfold homotopy. intro y.
    exact ((ap g (ϵ y)) ⁻¹ · (η (h y))⁻¹).

    refine '(pair g _).
    apply pair.

    - intros x.
      exact (η x).

    - intros y.
      exact ((ap f (γ y)) · (ϵ y)).
  Defined.

  Definition ishae
    := ∑ (g: B → A) (η:(id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)),
      ∏ (x:A), (ap f (η x)) = (ϵ (f x))⁻¹.

  Definition qhinv_to_ishae : (qhinv f) → ishae.
  Proof.
    intros H. elim H. intros g H0. elim H0. intros η ϵ. clear H H0.
    unfold ishae. refine '(pair g _). refine '(pair η _).
    cbv beta.

    set (ϵ' :=(fun (y:B) =>
                  (ϵ ((f∘g)y))⁻¹ · (ap f (η (g y))⁻¹) · (ϵ y))).
    refine '(pair ϵ' _).
    cbv beta.

    intros x.

    assert (H₀: ((ap f ((η ((g∘f) x))⁻¹)) · (ϵ (f x)))
                = ((ϵ ((f∘g∘f) x)) · (ap f ((η x)⁻¹)))).
    lhs ((ap (f∘g∘f) ((η x)⁻¹)) · (ϵ (f x))).
    cancel.
    rhs (ap f (ap (g∘f) ((η x)⁻¹))).
    exact ((apCompose (g∘f) f (η x)⁻¹)⁻¹).
    apply (ap (ap f)).
    exact (ap_homotopy (g∘f) (fun (x:A) => (η x)⁻¹) x).

    pose (ϵnat := (naturality_of_homotopy ϵ
                     ((f∘g∘f) x) (f x) (ap f ((η x)⁻¹)))).


    inverse.
    lhs (ϵ ((f ∘ g ∘ f) x) · ap (id B) (ap f (η x) ⁻¹)).
    cancel.
    exact ((apId (ap f (η x) ⁻¹))⁻¹).
    lhs (ap (f ∘ g) (ap f (η x) ⁻¹) · ϵ (f x)).
    exact ϵnat.
    cancel.
    exact ((apCompose f (f∘g) ((η x)⁻¹))⁻¹).

    pose (y₀ := (f x)).
    change (f x) with y₀ in H₀.
    change ((f ∘ g ∘ f) x) with ((f∘g) y₀) in H₀.
    change ((g∘f) x) with (g y₀) in H₀.

    assert (H₁: (ap f ((η x) ⁻¹)) = (ϵ' y₀)).
    inverse.
    apply (@eqlcancel B B ((f ∘ g) ((f ∘ g) y₀)) ((f ∘ g) y₀) y₀
             (ϵ ((f ∘ g) y₀)) (ϵ' y₀) (ap f (η x) ⁻¹)).
    (* why `unfold ϵ'` does not work???? *)
    lhs ((ϵ ((f∘g) y₀)) · ((ϵ ((f∘g) y₀)) ⁻¹
                             · (ap f (η (g y₀)) ⁻¹) · (ϵ y₀))).
    cancel.
    lhs (((ϵ ((f ∘ g) y₀)) · (ϵ ((f ∘ g) y₀)) ⁻¹) ·
           ((ap f (η (g y₀)) ⁻¹) · (ϵ y₀)) ).
    - set (T1 := (ϵ ((f ∘ g) y₀))).
      set (T2 := ((ap f (η (g y₀)) ⁻¹))).
      set (T3 := (ϵ y₀)).
      lhs (T1 · ((T1 ⁻¹) · (T2 · T3))).
      cancel.
      exact ((eqassoc (T1 ⁻¹) T2 T3)⁻¹).
      exact (eqassoc T1 (T1 ⁻¹) (T2 · T3)).

    - set (T1 := (ϵ ((f ∘ g) y₀))).
      set (T2 := (ap f (η (g y₀)) ⁻¹)).
      set (T3 := (ϵ y₀)).
      lhs (refl (f ((g ∘ f) (g y₀))) · (T2·T3)).
      cancel.
      exact (eqrinv T1).
      lhs (T2·T3).
      exact (eqlu(T2·T3)).
      apply (@eqlcancel B B
               ((f ∘ g) y₀) ((f ∘ g) ((f ∘ g) y₀)) y₀
               (T1⁻¹) (T2·T3) (T1 · ap f (η x) ⁻¹)).
      rhs (ap f ((η x)⁻¹)).
      rhs ((T1⁻¹) · (T1) · (ap f ((η x)⁻¹))).
      exact ((eqassoc (T1⁻¹) (T1) (ap f ((η x)⁻¹)))⁻¹).
      rhs ((refl ((f ∘ g) y₀)) · (ap f ((η x)⁻¹))).
      cancel.
      exact ((eqlinv T1)⁻¹).
      exact ((eqlu(ap f ((η x)⁻¹)))⁻¹).

      lhs (ϵ' y₀).
      lhs (T1⁻¹ · T2 · T3).
      exact (eqassoc (T1⁻¹) T2 T3).
      exact (refl (ϵ' y₀)).

      change (ϵ' y₀) with (T1⁻¹ · T2 · T3).

      change (ϵ ((f ∘ g) y₀)) with T1 in H₀.
      change (ap f (η (g y₀))⁻¹) with T2 in H₀.
      change (ϵ y₀) with T3 in H₀.
      apply (@eqlcancel B B
               ((f ∘ g) ((f ∘ g) y₀)) (((f∘g) y₀)) y₀
               T1 (T1 ⁻¹ · T2 · T3) (ap f (η x) ⁻¹)).
      lhs ((T1)·((T1⁻¹) · (T2 · T3))).
      cancel.
      exact ((eqassoc (T1 ⁻¹) T2 T3)⁻¹).
      lhs ((T1 · (T1 ⁻¹)) · (T2 · T3)).
      exact (eqassoc (T1) (T1 ⁻¹) (T2 · T3)).
      lhs ((refl ((f ∘ g) ((f ∘ g) y₀))) · (T2 · T3)).
      cancel.
      exact (eqrinv T1).
      lhs (T2 · T3).
      exact (eqlu(T2·T3)).

      exact H₀.

    - apply inveq_to_eqinv.
      lhs (ap f ((η x) ⁻¹)).
      inverse.
      exact (apInv f (η x)).

      exact H₁.

  Defined.

End HomotopyEquivalence.

Notation isequiv := ishae.
(* Notation "f ':' A '≃' B" := (@isequiv A B f) (at level 70, no associativity). *)

Definition hEquivalence (A B:Type) := (∑ (f: A → B), (isequiv f)).

Notation "A '≃' B" := (hEquivalence A B).

Definition heqv {A B:Type} (equiv:A≃B) := (pr₁ equiv)
    : A → B.
Coercion heqv : hEquivalence >-> Funclass.

Definition heqvInv {A B: Type} (equiv:A ≃B) := (pr₁ (pr₂ equiv))
    : B → A.

Definition heqvUnit {A B:Type} (equiv:A ≃B) :=  (pr₁ (pr₂ (pr₂ equiv)))
    : (id A) ∼ ((heqvInv equiv) ∘ (heqv equiv)).

Definition heqvCounit {A B:Type} (equiv:A≃B) := (pr₁ (pr₂ (pr₂ (pr₂ equiv))))
    : ((heqv equiv) ∘ (heqvInv equiv)) ∼ (id B).

Definition idtoeqv0 {A B: Type} : (A = B) → (A ≃ B).
Proof.
  intros p.
  refine '(pair (@transport Type (id Type) A B p) _).
  cbv beta. apply qhinv_to_ishae.
  elim p. intros A0. simpl.
  unfold qhinv.
  refine '(pair (id A0) _). cbv beta.
  apply pair.
  - unfold hunit. intros x. cbv. exact (refl x).
  - unfold hcounit. intros x. cbv. exact (refl x).
Defined.

(********************)
(* Univalence Axiom *)
(********************)

Symbol ua : ∏ {A B:Type}, (A≃B) → (A=B).
Symbol uaUniq : ∏ {A B:Type}, (id (A=B)) ∼ ((@ua A B)∘(@idtoeqv0 A B)).
Symbol uaComp : ∏ {A B:Type}, ((@idtoeqv0 A B) ∘ (@ua A B)) ∼ (id (A≃B)).
Symbol uaRCoh
  : ∏ {A B:Type} (p:A=B), (ap idtoeqv0 (uaUniq p)) = ((uaComp (idtoeqv0 p)) ⁻¹).

Theorem idtoeqv {A B:Type}: (A=B) ≃ (A≃B).
Proof.
  refine '(pair idtoeqv0 (pair ua _)). simpl.
  refine '(pair uaUniq _). simpl.
  refine '(pair uaComp _). simpl.
  exact uaRCoh.
Defined.

(* Eval cbv in (heqvInv idtoeqv). *)
(* Eval cbv in (heqvUnit idtoeqv). *)
(* Eval cbv in (heqvCounit idtoeqv). *)

(* Definition fAppend {A B:Type} {f g:A→B} (p:f=g) {C:Type} (h:B→C) := *)
(*   (funext (hAppend (happly p) h)): h∘f = h∘g. *)
