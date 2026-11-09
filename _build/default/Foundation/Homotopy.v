Require Export HoTTM.Foundation.Equality.

Delimit Scope function_scope with hmtp.

Definition homotopy {A: Type} {B: A → Type} (f g : (∏ (x:A), B x))
  := ∏ (x:A), ((f x) = (g x) :> (B x)).

Bind Scope function_scope with homotopy.

Arguments homotopy {_ _} f g.

Notation "f '∼' g" := (homotopy f g) : function_scope.
Notation "f '∼' g : A '→' B" := (@homotopy A (Map.const A B) f g) : function_scope.

Module Homotopy.

  Theorem naturality  (* naturality_of_homotopy *)
    : ∏ {A B: Type} {f g: A → B} (H: f ∼ g) (x y: A) (p: x = y),
      (H x) · (ap g p) = (ap f p) · (H y).
  (* Homotopy as a natural transformation between functions *)
  Proof.
    intros A B f g H x y p. elim p. intros x₀.

    assert (L : (H x₀ · ap g (refl x₀)) = (H x₀)).
    simpl. exact ((Eq.counit (H x₀))⁻¹).

    assert (R : (ap f (refl x₀) · H x₀ = (H x₀))).
    assert (R₀ : ap f (refl x₀) = refl (f x₀)).
    simpl. exact (refl (refl (f x₀))).
    assert (R₁ : (ap f (refl x₀) · H x₀) = (refl (f x₀)) · H x₀).
    exact (ap (fun X => (X · (H x₀))) R₀). clear R₀.
    assert (R₂ : (refl (f x₀) · H x₀) = (H x₀)).
    exact (Eq.unit(H x₀)).
    exact (R₁ · R₂).

    exact (L · R⁻¹).
  Defined.

  Definition inv {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} :=
    (λ H x ↦ (H x)⁻¹) : (f∼g) → (g∼f).

  Local Notation "H '⁻¹'" := (inv H%_hmtp) : function_scope.

  Definition unit {A B: Type} (f: A → B) (g: B → A) := ((id A) ∼ (g∘f)).
  Definition counit {A B: Type} (f: A → B) (g: B → A) := ((f∘g) ∼ (id B)).

  Definition linv {A B: Type} (f: A → B) := ∑ (g: B → A), (unit f g).
  Definition linv_fun {A B: Type} (f: A → B) := (λ (G: linv f) ↦ (G.1)).
  Coercion linv_fun : linv >-> Funclass.

  Definition rinv {A B: Type} (f: A → B) := ∑ (g: B → A), (counit f g).
  Definition rinv_fun {A B: Type} (f: A → B) := (λ (G: rinv f) ↦ (G.1)).
  Coercion rinv_fun : rinv >-> Funclass.

  Definition qinv {A B: Type} (f: A → B) :=
    ∑ (g: B → A), ((unit f g)×(counit f g)).
  Definition qinv_fun {A B: Type} (f: A → B) := (λ (G: qinv f) ↦ (G.1)).
  Coercion qinv_fun : qinv >-> Funclass.

  Definition qinv_to_linv {A B: Type} (f: A → B)
    := (fun (G: qinv f) => ((pr₁ G), (pr₁ (pr₂ G))))
      : (qinv f) → (linv f).
  Coercion qinv_to_linv : qinv >-> linv.

  Definition qinv_to_rinv {A B: Type} (f: A → B)
    := (fun (G: qinv f) => ((pr₁ G), (pr₂ (pr₂ G))))
      : qinv f → rinv f.
  Coercion qinv_to_rinv : qinv >-> rinv.

  Definition biinv {A B: Type} (f: A → B) := (linv f) × (rinv f).

  Theorem iff_qinv_biinv {A B: Type} (f: A → B): (qinv f) ↔ (biinv f).
  Proof.
    refine '(_, _).
    - intro H₀. elim H₀. intros g H. elim H.
      exact (λ η ϵ ↦ ((g, η), (g, ϵ))).
    - intro Hbi; elim Hbi; clear Hbi.
      intros G; elim G. intros g η; clear G.
      intros H; elim H; intros h ϵ; clear H.
      assert (γ : g ∼ h).
      intro y. exact ((ap g (ϵ y)) ⁻¹·(η (h y))⁻¹).
      exact (g, ((λ x ↦ η x), (λ y ↦ (ap f (γ y)) · (ϵ y)))).
  Defined.

  Theorem apHmtp {A:Type} (f: A → A) (H: f ∼ (id A)) (x: A):
    (ap f (H x)) =(H (f x)).
  (* HoTTBook 2.4.4 *)  (* ap_homotopy *)
  Proof.
    assert (H₀ : (H (f x)) · (ap (id A) (H x)) = (ap f (H x)) · (H x)).
    exact (Homotopy.naturality H (f x) x (H x)).

    assert (H₁ : (H (f x)) · ap (id A) (H x) = (H (f x)) · H x).
    exact (ap (fun X => (H (f x) · X)) (apId (H x))).

    assert (H₂ : H (f x) · H x = ap f (H x) · H x).
    exact (H₁⁻¹ · H₀). clear H₀ H₁.

    assert (H₃ : H (f x) · H x · (H x) ⁻¹ = ap f (H x) · H x · (H x) ⁻¹).
    exact (ap (fun X => (X · (H x)⁻¹)) H₂). clear H₂.

    assert (H₄ : H (f x) · (H x · (H x) ⁻¹) = ap f (H x) · (H x · (H x) ⁻¹)).
    exact ((Eq.assoc (H (f x)) (H x) (H x)⁻¹) · (H₃) ·
             (Eq.assoc (ap f (H x)) (H x) ((H x) ⁻¹))⁻¹). clear H₃.

    assert (H₅ : (H (f x) = H (f x) · (H x · (H x) ⁻¹))
                   × (ap f (H x) · (H x · (H x) ⁻¹) = (ap f (H x)))).
    refine '(_, _).
    - assert (H₆ : H (f x) · (refl (f x)) = H (f x) · (H x · (H x) ⁻¹)).
      exact (ap (fun X => (H (f x) · X)) (Eq.rinv (H x))⁻¹).
      assert (H₇ : H (f x) = H (f x) · refl (f x)).
      exact (Eq.counit (H (f x))).
      exact (H₇ · H₆).
    - assert (H₈ : ap f (H x) · (H x · (H x) ⁻¹) = ap f (H x) · (refl (f x))).
      exact (ap (fun X => (ap f (H x) · X)) (Eq.rinv (H x))).
      assert (H₉ : ap f (H x) · refl (f x) = ap f (H x)).
      exact ((Eq.counit (ap f (H x)))⁻¹).
      exact (H₈ · H₉).
    - elim H₅; intros H₁₀ H₁₁; clear H₅.
      exact (H₁₀ · H₄ · H₁₁)⁻¹.
  Defined.

  Definition islcoh {A B: Type} {f:A→B} {g:B→A}
    (η: (id A) ∼ (g∘f)) (ϵ:(f∘g)∼(id B)) :=
    ∏ (y:B), (ap g (ϵ y)) = (η (g y))⁻¹.

  Definition isrcoh {A B: Type} {f:A→B} {g:B→A}
    (η: (id A) ∼ (g∘f)) (ϵ:(f∘g)∼(id B)) :=
    ∏ (x:A), (ap f (η x)) = (ϵ (f x))⁻¹.

  Definition lcoh {A B: Type} {f:A→B} {g:B→A} (η: (id A) ∼ (g∘f))
    (* mnemonic: involves the function g on the left of (g∘f) *)
    := ∑ (ϵ:(f∘g)∼(id B)), (islcoh η ϵ).

  Definition rcoh {A B: Type} {f:A→B} {g:B→A} (ϵ: (f∘g) ∼ (id B))
    (* mnemonic: involves the function f on the right of (g∘f) *)
    := ∑ (η:(id A)∼(g∘f)), (isrcoh η ϵ).

  Theorem lcoh_to_rcoh {A B: Type} {f:A→B} {g:B→A}
    (η: (id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)):
    (islcoh η ϵ) → (isrcoh η ϵ).
  (* HoTT Book, Lem 4.2.2 "(ϵ,_) : lcoh(η) ↔ (η,_) : rcoh(ϵ)" *)
  Proof.
    intros υ x.

    set (GL := (ap f (η x))).
    set (GR := (ϵ (f x))).

    pose (ηnat
          := (Homotopy.naturality η x ((g∘f) x) (η x))).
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
    exact (@Eq.lcancel B (f x) ((f∘g∘f) x) ((f∘g∘f∘g∘f) x)
             GL (ap (f ∘ g ∘ f) (η x)) (ap f (η ((g ∘ f) x))) ηnat₀).
    clear ηnat₀.
    assert (ηnat₂ : GL · ap (f∘g∘f) (η x) = GL · (ϵ ((f∘g∘f) x)) ⁻¹).
    lhs (GL · ap (f ∘ g) (ϵ (f x)) ⁻¹). exact ηnat₁.
    cancel.
    lhs ((ap (f ∘ g) (ϵ (f x)))⁻¹).
    exact (apInv (f∘g) (ϵ (f x))).
    apply inveq_to_eqinv.
    lhs (ap (f∘g) (ϵ (f x))).
    exact (Eq.invol (ap (f ∘ g) (ϵ (f x)))).
    exact (apHmtp (f∘g) ϵ (f x)).
    clear ηnat₁.

    assert (ηnat₃: (ap (f ∘ g ∘ f) (η x)) = ((ϵ ((f ∘ g ∘ f) x))⁻¹)).
    exact (@Eq.lcancel B (f x) ((f∘g∘f) x) ((f∘g∘f∘g∘f) x)
             GL (ap (f ∘ g ∘ f) (η x)) ((ϵ ((f ∘ g ∘ f) x)) ⁻¹) ηnat₂).
    clear ηnat₂.

    pose (ϵnat := (Homotopy.naturality ϵ (f x) ((f∘g∘f) x) (ap f (η x)))).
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
    exact (Eq.linv (ϵ ((f ∘ g ∘ f) x))).
    exact (ϵnat₀). clear ϵnat₀.

    apply (@Eq.lcancel B ((f∘g∘f) x) (f x) ((f∘g∘f) x) GR GL (GR⁻¹)).
    rhs (refl ((f ∘ g ∘ f) x)).
    exact ((Eq.rinv GR)⁻¹).

    exact ϵnat₁.
  Defined.

  Theorem cohRecpr {A B: Type} {f:A→B} {g:B→A}
    (η: (id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)):
    (islcoh η ϵ)↔(isrcoh η ϵ).
  (* (ϵ,_) ∈ (lcoh η) ↔ (η,_) ∈ (rcoh ϵ) *)
  Proof.
    refine '(_, _).
    - exact (lcoh_to_rcoh η ϵ).
    - pose (H := lcoh_to_rcoh ϵ⁻¹ η⁻¹).
      intros H0.
      assert (H1: (∏ y : A, ap f (η ⁻¹%hmtp y) = (ϵ ⁻¹%hmtp (f y)) ⁻¹)).
      intros y. (* apply inveqinv_to_eq. *)
      lhs (ap f (η y)⁻¹). rhs (ϵ (f y)).
      unfold inv. exact (Eq.invol (ϵ (f y)))⁻¹.
      apply inveqinv_to_eq.
      lhs (ap f (η y)). lhs (ap f (η y))⁻¹ ⁻¹.
      apply (ap (λ X ↦ X⁻¹)). exact (apInv f (η y)).
      exact (Eq.invol (ap f (η y))). exact (H0 y).
      pose (H2 := (H H1)).
      intro x.
      lhs (ap g (ϵ ⁻¹%hmtp x))⁻¹. rhs (ap g (ϵ ⁻¹%hmtp x)⁻¹).
      exact (apInv g (ϵ ⁻¹%hmtp x)).
      apply (ap (ap g )). unfold inv. exact ((Eq.invol (ϵ x))⁻¹).
      rhs (η ⁻¹%hmtp (g x)) ⁻¹ ⁻¹. unfold inv. exact (Eq.invol (η (g x)) ⁻¹).
      apply (ap (λ X ↦ X⁻¹)). exact (H2 x).
  Defined.

  Definition ishae {A B: Type} (f: A → B) :=
    ∑ (g: B → A) (η:(id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)),
      (isrcoh η ϵ).

  Definition qinv_to_ishae {A B: Type} (f: A → B): (qinv f) → (ishae f).
  Proof.
    intros H. elim H. intros g H0. elim H0. intros η ϵ. clear H H0.
    unfold ishae. refine '(g, _). refine '(η, _).
    cbv beta.

    set (ϵ' :=(fun (y:B) =>
                  (ϵ ((f∘g)y))⁻¹ · (ap f (η (g y))⁻¹) · (ϵ y))).
    refine '(ϵ', _).
    cbv beta.

    intros x.

    assert (H₀: ((ap f ((η ((g∘f) x))⁻¹)) · (ϵ (f x)))
                = ((ϵ ((f∘g∘f) x)) · (ap f ((η x)⁻¹)))).
    lhs ((ap (f∘g∘f) ((η x)⁻¹)) · (ϵ (f x))).
    cancel.
    rhs (ap f (ap (g∘f) ((η x)⁻¹))).
    exact ((apCompose (g∘f) f (η x)⁻¹)⁻¹).
    apply (ap (ap f)).
    exact ((apHmtp (g∘f) (λ (x:A) ↦ (η x)⁻¹) x)⁻¹).

    pose (ϵnat := (naturality ϵ ((f∘g∘f) x) (f x) (ap f ((η x)⁻¹)))).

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
    apply (@Eq.lcancel B ((f ∘ g) ((f ∘ g) y₀)) ((f ∘ g) y₀) y₀
             (ϵ ((f ∘ g) y₀)) (ϵ' y₀) (ap f (η x) ⁻¹)).
    (* why `unfold ϵ'` does not work???? *)
    lhs ((ϵ ((f∘g) y₀)) · ((ϵ ((f∘g) y₀)) ⁻¹
                             · (ap f (η (g y₀)) ⁻¹) · (ϵ y₀))).
    (* cancel. *)
    lhs (((ϵ ((f ∘ g) y₀)) · (ϵ ((f ∘ g) y₀)) ⁻¹) ·
           ((ap f (η (g y₀)) ⁻¹) · (ϵ y₀)) ).
    - set (T1 := (ϵ ((f ∘ g) y₀))).
      set (T2 := ((ap f (η (g y₀)) ⁻¹))).
      set (T3 := (ϵ y₀)).
      lhs (T1 · ((T1 ⁻¹) · (T2 · T3))).
      cancel.
      exact ((Eq.assoc (T1 ⁻¹) T2 T3)⁻¹).
      exact (Eq.assoc T1 (T1 ⁻¹) (T2 · T3)).

    - set (T1 := (ϵ ((f ∘ g) y₀))).
      set (T2 := (ap f (η (g y₀)) ⁻¹)).
      set (T3 := (ϵ y₀)).
      lhs (refl (f ((g ∘ f) (g y₀))) · (T2·T3)).
      apply (ap (λ X ↦ X·(T2·T3))).
      exact (Eq.rinv T1).
      lhs (T2·T3).
      exact (Eq.unit (T2·T3)).
      apply (@Eq.lcancel B
               ((f ∘ g) y₀) ((f ∘ g) ((f ∘ g) y₀)) y₀
               (T1⁻¹) (T2·T3) (T1 · ap f (η x) ⁻¹)).
      rhs (ap f ((η x)⁻¹)).
      rhs ((T1⁻¹) · (T1) · (ap f ((η x)⁻¹))).
      exact ((Eq.assoc (T1⁻¹) (T1) (ap f ((η x)⁻¹)))⁻¹).
      rhs ((refl ((f ∘ g) y₀)) · (ap f ((η x)⁻¹))).
      apply (ap (λ X ↦ X·(ap f (η x)⁻¹))).
      exact ((Eq.linv T1)⁻¹).
      exact ((Eq.unit (ap f ((η x)⁻¹)))⁻¹).

      lhs (ϵ' y₀).
      lhs (T1⁻¹ · T2 · T3).
      exact (Eq.assoc (T1⁻¹) T2 T3).
      exact (refl (ϵ' y₀)).

      change (ϵ' y₀) with (T1⁻¹ · T2 · T3).

      change (ϵ ((f ∘ g) y₀)) with T1 in H₀.
      change (ap f (η (g y₀))⁻¹) with T2 in H₀.
      change (ϵ y₀) with T3 in H₀.
      apply (@Eq.lcancel B
               ((f ∘ g) ((f ∘ g) y₀)) (((f∘g) y₀)) y₀
               T1 (T1 ⁻¹ · T2 · T3) (ap f (η x) ⁻¹)).
      lhs ((T1)·((T1⁻¹) · (T2 · T3))).
      cancel.
      exact ((Eq.assoc (T1 ⁻¹) T2 T3)⁻¹).
      lhs ((T1 · (T1 ⁻¹)) · (T2 · T3)).
      exact (Eq.assoc (T1) (T1 ⁻¹) (T2 · T3)).
      lhs ((refl ((f ∘ g) ((f ∘ g) y₀))) · (T2 · T3)).
      apply (ap (λ X ↦ X·(T2·T3))).
      exact (Eq.rinv T1).
      lhs (T2 · T3).
      exact (Eq.unit (T2·T3)).

      exact H₀.

    - apply inveq_to_eqinv.
      lhs (ap f ((η x) ⁻¹)).
      inverse.
      exact (apInv f (η x)).

      exact H₁.
  Defined.
End Homotopy.
Export (coercions) Homotopy.

Notation "H '⁻¹'" := (Homotopy.inv H%_hmtp) : function_scope.
Notation apHmtp := Homotopy.apHmtp.

Definition happly {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} : (f=g) → (f∼g).
  intro p; elim p. intro f0.
  unfold homotopy. intros x0. exact (refl (f0 x0)).
Defined.

Axiom funext : ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x}, (f ∼ g) → (f = g).

Definition isContr (A:Type) := ∑ (a:A), (Map.const A a) ∼ (id A).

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
