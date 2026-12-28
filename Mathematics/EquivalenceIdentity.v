(** * Equality of equivalences *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Equiv.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export DependentSums.

Definition pt_eq_induction {A : Type} {B : A → Type} (f : ∏ x, B x)
  (P : ∏ g : ∏ x, B x, (f ∼ g) → Type) (d : P f (λ x ↦ refl (f x)))
  (g : ∏ x, B x) (h : f ∼ g) : P g h :=
  transport (P g) (happly_funext f h)
    (eq_dom_rect f (λ g p ↦ P g (happly p)) d g (funext_equiv _ _ h)).

Local Definition identity_hae_contr (A : Type) : is_contractible (is_equiv (id A)).
Proof.
  pose (base := {| HalfAdjointEquivalence.inverse := id A; HalfAdjointEquivalence.counit := λ x ↦ refl x;
    HalfAdjointEquivalence.right_coherence := @RightCoherence.literal A A (id A) (id A) (λ x ↦ refl x)
      {| unit := λ x ↦ refl x; witness := λ x ↦ refl (refl x) |} |}
      : is_equiv (id A)).
  refine '(base, _).
  intros [g eps [eta coh]]. revert eps coh. revert g eta.
  refine '(pt_eq_induction (id A) (λ g eta ↦ ∏ (eps : g ∼ id A)
    (coh : ∏ x, ap (id A) (eta x) = (eps x)⁻¹%_eq),
    base = @HalfAdjointEquivalence.literal A A (id A)
      {| inverse := g; counit := eps;
         right_coherence := @RightCoherence.literal A A (id A) g eps
           {| unit := eta; witness := coh |} |}) _).
  intros eps coh.
  pose (T := ∏ x : A, ∑ p : x = x, refl x = p⁻¹%_eq).
  pose (pack := λ s : T ↦
    ({| HalfAdjointEquivalence.inverse := id A; HalfAdjointEquivalence.counit := λ x ↦ (s x).1;
        HalfAdjointEquivalence.right_coherence := @RightCoherence.literal A A (id A) (id A) (λ x ↦ (s x).1)
          {| unit := λ x ↦ refl x; witness := λ x ↦ (s x).2 |} |}
      : is_equiv (id A))).
  pose (s := (λ x : A ↦ @Sig.pair (x = x) (λ p ↦ refl x = p⁻¹%_eq) (refl x) (refl (refl x))) : T).
  pose (t := (λ x : A ↦ @Sig.pair (x = x) (λ p ↦ refl x = p⁻¹%_eq) (eps x) (coh x)) : T).
  change (pack s = pack t). apply (ap pack). refine '(funext_equiv _ _ _). intro x.
  pose (c := Equivalence.contractible_equiv_fiber (eq_inversion_equiv x x) (refl x)).
  exact ((c.2 (s x))⁻¹ · c.2 (t x))%_eq.
Defined.

Definition hae_unique {A B : Type} {f : A → B} (s t : is_equiv f) : s = t.
Proof.
  assert (h : ∏ e : A ≃ B, ∏ u v : is_equiv (Equiv.map e), u = v).
  { intro e. pathelim e.
  intros p.
  revert f s t e.
  elim p using eq_rect.
  clear A B p.
  intros T f s t e.
  intros u v.
    pose (c := identity_hae_contr T). exact ((c.2 u)⁻¹ · c.2 v)%_eq. }
  revert s. intros [g eps [eta coh]].
  exact (h {| Equiv.map := f; Equiv.inverse := g; Equiv.unit := eta; Equiv.counit := eps; Equiv.right_coherence := coh |}
    (@HalfAdjointEquivalence.literal A B f
      {| inverse := g; counit := eps;
         right_coherence := @RightCoherence.literal A B f g eps
           {| unit := eta; witness := coh |} |}) t).
Defined.

Definition equiv_eq_equiv_map_eq {A B : Type} (e d : A ≃ B) : (e = d) ≃ (Equiv.map e = Equiv.map d).
Proof.
  pose (s := equiv_inverse (equiv_sigma_isequiv A B)).
  revert e d. intros [f g eta eps c] [j k beta mu m].
  exact (equiv_compose (equiv_ap_equiv s _ _) (subtype_eq_equiv (λ _ ↦ hae_unique) _ _)).
Defined.

Definition equiv_postcompose_equiv {A B : Type} (e : A ≃ B) (T : Type) : (T ≃ A) ≃ (T ≃ B).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ d : T ≃ A ↦ equiv_compose d e;
             inverse := λ d : T ≃ B ↦ equiv_compose d (equiv_inverse e);
             unit := _; counit := _ |}.
  - intro d. apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (funext_equiv _ _ (λ x ↦ Equiv.unit e (d x))).
  - intro d. apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (funext_equiv _ _ (λ x ↦ Equiv.counit e (d x))).
Defined.
