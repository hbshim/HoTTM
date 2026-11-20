Require Export HoTTM.Foundation.Homotopy.

Notation isequiv := HalfAdjointEquivalence.
(* Notation "f ':' A '≃' B" := (@isequiv A B f) (at level 70, no associativity). *)

Inductive Equiv (A B:Type) := {
          eqv:> A → B;
       eqvInv:  B → A;
      eqvUnit: (id A) ∼ (eqvInv ∘ eqv);
    eqvCounit: (eqv ∘ eqvInv) ∼ (id B);
      eqvRCoh: ∏ (x:A), ap eqv (eqvUnit x) = (eqvCounit (eqv x))⁻¹
  }.

Arguments eqv       {A B} _.
Arguments eqvInv    {A B} _.
Arguments eqvUnit   {A B} _.
Arguments eqvCounit {A B} _.
Arguments eqvRCoh   {A B} _.

Notation "A '≃' B" := (Equiv A B): type_scope.

Definition equiv_left_coherence {A B:Type} (e:A≃B)
  : ∏ (y:B), ap (eqvInv e) (eqvCounit e y) = (eqvUnit e (eqvInv e y))⁻¹ :=
  (cohRecpr (eqvUnit e) (eqvCounit e)).2 (eqvRCoh e).

Definition idtoequiv {A B: Type} : (A = B) → (A ≃ B).
Proof.
  intros p. elim p. intro A0.
  refine '{|
             eqv := id A0;
             eqvInv := id A0;
             eqvUnit := (λ x ↦ (refl x));
             eqvCounit := (λ x ↦ (refl x));
             eqvRCoh := _
           |}.
  intros x0. cbv. exact (refl (refl x0)).
Defined.

(********************)
(* Univalence Axiom *)
(********************)

Axiom ua     : ∏ {A B:Type}, (A≃B) → (A=B).
Axiom ua_unit : ∏ {A B:Type}, (id (A=B)) ∼ ((@ua A B)∘(@idtoequiv A B)).
Axiom ua_counit : ∏ {A B:Type}, ((@idtoequiv A B) ∘ (@ua A B)) ∼ (id (A≃B)).
Axiom ua_right_coherence : ∏ {A B:Type} (p:A=B),
  ap idtoequiv (ua_unit p) = (ua_counit (idtoequiv p))⁻¹.

Definition univalence_equiv (A B:Type) : (A=B) ≃ (A≃B) :=
  {|
    eqv       := @idtoequiv A B;
    eqvInv    := @ua      A B;
    eqvUnit   := @ua_unit  A B;
    eqvCounit := @ua_counit  A B;
    eqvRCoh   := @ua_right_coherence  A B
  |}.

Definition equiv_path_ind (A B:Type) (C:(A≃B)→Type) :=
  (λ H e ↦ (@transport (A≃B) C (idtoequiv (ua e)) e (ua_counit e) (H (ua e)))):
    (∏ (p:A=B), C (idtoequiv p)) → ∏ (e:A≃B), (C e).

Ltac2 pathelim0 (e : constr) := elim $e using equiv_path_ind.
Ltac2 Notation "pathelim" e(constr) := pathelim0 e.

Definition id_equiv (A:Type): (A≃A).
Proof.
  construct.
  - exact (id A).
  - exact (id A).
  - exact (λ x ↦ (refl x)).
  - exact (λ x ↦ (refl x)).
  - exact (λ x ↦ apId (refl x)).
Defined.

Definition ua_id_equiv (A:Type) :=
  (ua_unit (refl A))⁻¹ : (ua (id_equiv A)) = (refl A).

Theorem equiv_sigma_isequiv (A B:Type):
  (∑ (f:A→B), isequiv f) ≃ (Equiv A B).
Proof.
  construct.
  - intros H. elim H. intros f h.
    pose (ϵ := ishae_rinv f h).
    pose (c := ishae_rcoh f h).
    exact {| eqv := f; eqvInv := haeinv f h; eqvUnit := rcoh ϵ c;
             eqvCounit := ϵ; eqvRCoh := isrcoh ϵ c |}.
  - intros e. elim e. intros f g η ϵ c.
    exact (f, {| haeinv := g; ishae_rinv := ϵ;
                 ishae_rcoh := {| rcoh := η; isrcoh := c |} |}).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
  - intros e. elim e. intros f g η ϵ c. exact (refl _).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
Defined.

Theorem iff_sigma_qinv_equiv {A B:Type}: (∑ (f:A→B), QuasiInverse f) ↔ (Equiv A B).
Proof.
  construct.
  - intros H. elim H. intros f g.
    exact ((equiv_sigma_isequiv A B) (f, qinv_to_hae f g)).
  - intros e.
    exact (eqv e, {| qinv := eqvInv e; islqinv := eqvUnit e;
                     isrqinv := eqvCounit e |}).
Defined.

Theorem equiv_postcompose {A B:Type} (X:Type) (e:A≃B):
  (X → A) ≃ (X → B).
Proof.
  apply ((@iff_sigma_qinv_equiv (X→A) (X→B)).1).
  refine '(λ f ↦ e ∘ f, _).
  pathelim e. intros p. elim p. intros A0.
  exact {| qinv := id (X→A0);
           islqinv := (λ f ↦ refl f);
           isrqinv := (λ f ↦ refl f) |}.
Defined.

(********************)
(* SIGMA Identities equivalence *)
(********************)

Section SigmaIdentity.

  Context {A:Type} {B:A→Type}.

  Theorem sigma_eta (s: ∑(x:A),B x): s = ((s.1), (s.2)).
    (* Inductive `pair` is not judmental *)
    (* exact (refl {| pr1 := pr1 s; pr2 := pr2 s|}). *)
    elim s. intros x0 y0. cbv delta beta. hnf.
    exact (refl (x0, y0)).
  Defined.

  Definition sigma_path_encode (w w': ∑ (x:A), (B x)):
      (w = w')→(∑ (p : w.1 = w'.1), transport p (w.2) = w'.2).
  Proof.
    intros p. elim p. intros w''. elim w''. intros w''1 w''2. simpl.
    refine '(refl w''1, _). cbv. exact (refl w''2).
  Defined.

  Definition sigma_path_decode (w w': ∑ (x:A), (B x)):
      (∑ (p : w.1 = w'.1), transport p (w.2) = w'.2)→(w = w').
  Proof.
    elim w. intros w1 w2. clear w.
    elim w'. intros w'1 w'2. clear w'.
    change ((w1,w2).1) with (w1). change ((w1,w2).2) with (w2).
    change ((w'1,w'2).1) with (w'1). change ((w'1,w'2).2) with (w'2).
    intros H0. elim H0. clear H0. intros p1. revert w2 w'2.
    elim p1. clear w'1 p1. simpl.
    cbv. intros x w2 w'2 p2. elim p2. intros y.
    exact (refl (x, y)).
  Defined.

  Theorem equiv_sigma_path (w w': ∑ (x:A), (B x)):
    (w = w') ≃ (∑ (p : w.1 = w'.1), transport p (w.2) = w'.2).
  Proof.
    apply iff_sigma_qinv_equiv.1.
    refine '((sigma_path_encode w w'), _). simpl.
    refine '{| qinv := sigma_path_decode w w'; islqinv := _; isrqinv := _ |}.
    - unfold unit.
      intros p. elim p. intros w0. lhs (refl w0).
      unfold Map.compose. elim w0. intros x0 y0. simpl.
      exact (refl (refl (x0, y0))).
    - unfold counit.
      elim w. intros x y. elim w'. intros x' y'. clear w w'.
      intros q. elim q. intros q1. clear q.
      change (x = x') in q1. revert y y'. elim q1.
      intros x0 y y' q2. change (y = y') in q2. elim q2.
      intros y0. cbv.
      exact (refl (refl x0, refl y0)).
  Defined.

End SigmaIdentity.

Module Fiber.
  Inductive Fiber {A B:Type} (f:A→B) (y:B) :=
    { pt: A;
      eq: (f pt) = y
    }.
  Arguments pt {A B f y} _.
  Arguments eq {A B f y} _.

  Local Definition encode {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y)
    : (u0 = u1) → (∑ (γ:pt u0 = pt u1), ap f γ · eq u1 = eq u0).
  Proof.
    intros p. elim p. intros u.
    exact (refl (pt u), Eq.unit (eq u)).
  Defined.

  Local Definition decode {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y)
    : (∑ (γ:pt u0 = pt u1), ap f γ · eq u1 = eq u0) → (u0 = u1).
  Proof.
    elim u0. intros x0 e0. elim u1. intros x1 e1.
    intros data. elim data. clear data. simpl. intros γ.
    revert e0 e1. elim γ. intros x e0 e1 compatibility.
    exact (ap (λ e ↦ {| pt := x; eq := e |})
              ((Eq.unit e1)⁻¹ · compatibility)⁻¹).
  Defined.

  Theorem equiv_path {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y):
    (u0 = u1) ≃ (∑ (γ:pt u0 = pt u1), ap f γ · eq u1 = eq u0).
  Proof.
    apply iff_sigma_qinv_equiv.1.
    refine '(encode u0 u1, {| qinv := decode u0 u1; islqinv := _; isrqinv := _ |}).
    - intros p. elim p. intros u. elim u. intros x e.
      revert e. generalize y. intros z e.
      revert z e. apply (eqBased_rect (f x)). exact (refl _).
    - elim u0. intros x0 e0. elim u1. intros x1 e1.
      intros data. elim data. clear data. simpl. intros γ.
      revert e0 e1. elim γ. intros x e0 e1 compatibility.
      revert e0 compatibility. apply (eqBased_rect (ap f (refl x) · e1)).
      revert e1. generalize y. intros z e.
      revert z e. apply (eqBased_rect (f x)). exact (refl _).
  Defined.
End Fiber.

Theorem equiv_sigma_contractible {A:Type} {B:A→Contr}:
  (∑ (x:A), B x) ≃ A.
Proof.
  apply iff_sigma_qinv_equiv.1.
  refine '(Sig.pr1, {| qinv := (λ x ↦ (x, contr_base (B x)));
                      islqinv := _; isrqinv := _ |}).
  - intros s. elim s. intros x y.
    exact (ap (λ z ↦ (x, z)) ((iscontr (B x) y)⁻¹)).
  - intros x. exact (refl x).
Defined.

Theorem equiv_contr_fib_section_endo {A:Type} {B:A→Contr}:
  (A → (∑ (x:A), B x)) ≃ (A→ A).
Proof.
  exact (equiv_postcompose A (@equiv_sigma_contractible A B)).
Defined.

Local Definition contractible_equiv_fiber {A B:Type} (e:A≃B) (y:B):
  ∑ (c:∑ (x:A), y = e x), contraction (∑ (x:A), y = e x) c.
Proof.
  revert y. pathelim e. intros p. elim p. intros X y.
  refine '((y, refl y), _).
  intros s. elim s. intros x q.
  revert x q. apply (eqBased_rect y). exact (refl _).
Defined.

Theorem funext_weak {A:Type} {B:A→Contr}:
  ∑ (f:∏ (x:A), B x), contraction (∏ (x:A), B x) f.
Proof.
  (* Sections are a retract of the fiber of postcomposition over id. *)
  pose (C := ∑ (s:A → (∑ (x:A), B x)), id A = (λ x ↦ (s x).1)).
  pose (H := contractible_equiv_fiber (@equiv_contr_fib_section_endo A B) (id A)
    : ∑ (c:C), contraction C c).
  pose (pack := (λ (f:∏ (x:A), B x) ↦
    ((λ x ↦ (x, f x)), refl (id A))) : (∏ (x:A), B x) → C).
  pose (unpack := (λ (s:C) x ↦
    @transport A (λ x ↦ B x) (s.1 x).1 x ((happly s.2 x)⁻¹) (s.1 x).2)
    : C → (∏ (x:A), B x)).
  refine '(unpack H.1, _).
  intros f.
  exact (ap unpack (H.2 (pack f))).
Defined.

Local Definition based_path_contr {A:Type} (x:A) : Contr.
Proof.
  refine '{| contr := ∑ (y:A), x = y; contr_base := (x, refl x); iscontr := _ |}.
  intros s. elim s. intros y p.
  revert y p. apply (eqBased_rect x). exact (refl _).
Defined.

Theorem funext {A:Type} {B:A→Type} {f g: ∏ (x:A), B x}: (f ∼ g) → (f = g).
Proof.
  intros h.
  pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
  exact (ap (λ (s:∏ (x:A), ∑ (y:B x), f x = y) x ↦ (s x).1)
    ((H.2 (λ x ↦ (f x, refl (f x))))⁻¹ · H.2 (λ x ↦ (g x, h x)))).
Defined.

Section FunctionExtensionality.
  Context {A : Type} {B : A → Type} (f : ∏ x : A, B x).

  Local Definition based_section := ∏ x : A, ∑ (y : B x), f x = y.
  Local Definition reflexive_section : based_section := λ x ↦ (f x, refl (f x)).
  Local Definition project_section (s : based_section) : ∏ x : A, B x :=
    λ x ↦ (s x).1.

  Local Lemma happly_project_section (s : based_section)
    (p : reflexive_section = s) :
    happly (ap project_section p) = (λ x ↦ (s x).2).
  Proof.
    revert s p. apply (eqBased_rect reflexive_section).
    exact (refl _).
  Defined.

  Theorem happly_funext {g : ∏ x : A, B x} (h : f ∼ g) :
    happly (funext h) = h.
  Proof.
    pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
    pose (s := (λ x ↦ (g x, h x)) : based_section).
    exact (happly_project_section s ((H.2 reflexive_section)⁻¹ · H.2 s)).
  Defined.

  Theorem funext_happly {g : ∏ x : A, B x} (p : f = g) :
    funext (happly p) = p.
  Proof.
    revert g p. apply (eqBased_rect f).
    pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
    exact (ap (ap project_section) (Eq.linv (H.2 reflexive_section))).
  Defined.
End FunctionExtensionality.
