(** * Equality of equivalences *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Equiv.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export DependentSums.

Definition homotopy_induction {A : Type} {B : A → Type} (f : ∏ x, B x)
  (P : ∏ g : ∏ x, B x, (f ∼ g) → Type) (d : P f (λ x ↦ refl (f x)))
  (g : ∏ x, B x) (h : f ∼ g) : P g h :=
  transport (P g) (happly_funext f h)
    (eq_dom_rect f (λ g p ↦ P g (happly p)) d g (funext_equiv _ _ h)).

Local Definition identity_hae_contr@{hind hpaths +} (A : Type) : contr_pred (isequiv (id A)).
Proof.
  pose (base := {| haeinv := id A; ishae_rinv := λ x ↦ refl x;
    ishae_rcoh := @Build_RightCoherence A A (id A) (id A) (λ x ↦ refl x)
      (λ x ↦ refl x) (λ x ↦ refl (refl x)) |}
      : isequiv (id A)).
  refine '(base, _).
  intros [g eps [eta coh]]. revert eps coh. revert g eta.
  refine '(homotopy_induction@{_ _ _ _ hind} (id A) (λ g eta ↦ ∏ (eps : g ∼ id A)
    (coh : ∏ x, ap (id A) (eta x) = (eps x)⁻¹%_eq),
    base = @Build_HalfAdjointEquivalence A A (id A) g eps
      (@Build_RightCoherence A A (id A) g eps eta coh)) _).
  intros eps coh.
  pose (T := ∏ x : A, ∑ p : x = x, refl x = p⁻¹%_eq).
  pose (pack := λ s : T ↦
    ({| haeinv := id A; ishae_rinv := λ x ↦ (s x).1;
        ishae_rcoh := @Build_RightCoherence A A (id A) (id A) (λ x ↦ (s x).1)
          (λ x ↦ refl x) (λ x ↦ (s x).2) |}
      : isequiv (id A))).
  pose (s := (λ x : A ↦ @Sig.pair (x = x) (λ p ↦ refl x = p⁻¹%_eq) (refl x) (refl (refl x))) : T).
  pose (t := (λ x : A ↦ @Sig.pair (x = x) (λ p ↦ refl x = p⁻¹%_eq) (eps x) (coh x)) : T).
  change (pack s = pack t). apply (ap pack). refine '(funext_equiv@{_ _ _ hpaths} _ _ _). intro x.
  pose (c := Equivalence.contractible_equiv_fiber (eq_inversion_equiv x x) (refl x)).
  exact ((c.2 (s x))⁻¹ · c.2 (t x))%_eq.
Defined.

Definition hae_unique {A B : Type} {f : A → B} (s t : isequiv f) : s = t.
Proof.
  assert (h : ∏ e : A ≃ B, ∏ u v : isequiv (eqv e), u = v).
  { intro e. pathelim e.
  intros p.
  revert f s t e.
  elim p using eq_rect.
  clear A B p.
  intros T f s t e.
  intros u v.
    pose (c := identity_hae_contr T). exact ((c.2 u)⁻¹ · c.2 v)%_eq. }
  revert s. intros [g eps [eta coh]].
  exact (h {| eqv := f; eqvInv := g; eqvUnit := eta; eqvCounit := eps; eqvRCoh := coh |}
    (@Build_HalfAdjointEquivalence A B f g eps (@Build_RightCoherence A B f g eps eta coh)) t).
Defined.

Definition equiv_map_paths {A B : Type} (e d : A ≃ B) : (e = d) ≃ (eqv e = eqv d).
Proof.
  pose (s := equiv_inverse (equiv_sigma_isequiv A B)).
  revert e d. intros [f g eta eps c] [j k beta mu m].
  exact (equiv_compose (equiv_ap_equiv s _ _) (sigma_subtype_paths (λ _ ↦ hae_unique) _ _)).
Defined.

Definition equiv_postcompose_equiv {A B : Type} (e : A ≃ B) (T : Type) : (T ≃ A) ≃ (T ≃ B).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ d : T ≃ A ↦ equiv_compose d e;
             QuasiInvertibleMap.inv := λ d : T ≃ B ↦ equiv_compose d (equiv_inverse e);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro d. apply (eqvInv (equiv_map_paths _ _)). exact (funext_equiv _ _ (λ x ↦ eqvUnit e (d x))).
  - intro d. apply (eqvInv (equiv_map_paths _ _)). exact (funext_equiv _ _ (λ x ↦ eqvCounit e (d x))).
Defined.
