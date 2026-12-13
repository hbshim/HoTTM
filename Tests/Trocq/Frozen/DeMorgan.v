(* Test-owned example over the canonical HoTTM core. Refresh explicitly
   when the mathematical example used by the regression suite changes. *)
From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Foundation Require Import Equivalence.

Univalence Definition split_refutation (A B : Type) :
    ((A + B) → 0) = ((A → 0) × (B → 0)).
Proof.
  ua.
  apply sigma_quasi_inverse_iff_equiv.1.
  refine '(λ h ↦ (λ a ↦ h (Sum.inl a), λ b ↦ h (Sum.inr b)), _).
  construct.
  - intros h s. elim s.
    + exact h.1.
    + exact h.2.
  - intros h. apply (Equiv.map (funext_equiv _ _)). intro s. elim s.
    + intros a. exact (refl (h (Sum.inl a))).
    + intros b. exact (refl (h (Sum.inr b))).
  - intros h. elim h. intros na nb. exact (refl (na, nb)).
Defined.

Definition split_refutation_path (A B : Type) :
    ((A + B) → 0) = ((A → 0) × (B → 0)) := ua (split_refutation_equiv A B).
