(** * Sequential colimits and iteration *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Sequential.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import IdentityFamilies.

(** A cocone consists of a map from each stage and a chosen equality for
    each transition. The pair of [TypeSequence.incl] and [TypeSequence.cocone] gives the canonical
    cocone. Restricting a map along it recovers both components. *)
Definition maps_equiv {X : Nat → Type} (f : ∏ n, X n → X (Nat.succ n))
  (B : Type) :
  (∑ φ : ∏ n, X n → B, ∏ n x, φ n x = φ (Nat.succ n) (f n x)) ≃ (TypeSequence.colimit X f → B).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ TypeSequence.rec B s.1 s.2;
             QuasiInvertibleMap.inverse := λ k ↦ (λ n x ↦ k (TypeSequence.incl n x), λ n x ↦ ap k (TypeSequence.cocone n x));
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [φ h]. apply (Equiv.inverse (sigma_eq_equiv _ _)).
    refine '(@Sig.pair _ _ (refl _) _).
    rewrite <- (funext _ _). intro n.
    rewrite <- (funext _ _). intro x.
    exact ((TypeSequence.rec_beta_cocone X f B φ h n x)⁻¹%_eq).
  - intro k. rewrite <- (funext _ _).
    refine '(TypeSequence.rect (λ z ↦ _ = _) (λ _ _ ↦ refl _) _). intros n x.
    apply (Equiv.map (lift_eq_between_maps_boundary _ _ _)).
    exact (Eq.unit _ · (TypeSequence.rec_beta_cocone X f B _ _ n x)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition maps_to_prop@{i j h +} {X : Nat.Nat@{i} → Type@{j}} (step : ∏ n, X n → X (Nat.succ@{i} n))
  (P : Type) (prop : ∏ u v : P, u = v) : (TypeSequence.colimit@{h} X step → P) ≃ (∏ n, X n → P) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := λ f n x ↦ f (@TypeSequence.incl@{h} X step n x);
    QuasiInvertibleMap.inverse := λ d ↦ @TypeSequence.rec@{h _ _} X step P d (λ n x ↦ prop _ _);
    QuasiInvertibleMap.unit := λ f ↦ funext_equiv _ _ (λ z ↦ prop _ _); QuasiInvertibleMap.counit := λ d ↦ refl d |}.

Fixpoint iterate_from_zero@{i j |} {X : Nat.Nat@{i} → Type@{j}}
  (s : ∏ n, X n → X (Nat.succ@{i} n)) (a : X Nat.zero) (k : Nat.Nat@{i}) : X k :=
  match k with Nat.zero => a | Nat.succ n => s n (iterate_from_zero s a n) end.

Fixpoint iterate_stage@{i j h | i <= h, j <= h} {X : Nat.Nat@{i} → Type@{j}}
  (s : ∏ n, X n → X (Nat.succ@{i} n)) (p : Sig.Sig@{h} Nat.Nat@{i} X) (k : Nat.Nat@{i}) : Sig.Sig@{h} Nat.Nat@{i} X :=
  match k with Nat.zero => p | Nat.succ n => TypeSequence.F@{h} _ s (iterate_stage s p n) end.

Definition iterate_stage_succ@{i j h | i <= h, j <= h} {X : Nat.Nat@{i} → Type@{j}} (s : ∏ n, X n → X (Nat.succ@{i} n))
  (p : Sig.Sig@{h} Nat.Nat@{i} X) (k : Nat.Nat@{i}) :
  iterate_stage@{i j h} s (TypeSequence.F@{h} _ s p) k = iterate_stage@{i j h} s p (Nat.succ@{i} k).
Proof.
  elim k using Nat.Nat_rect.
  - exact (refl _).
  - intros n d. exact (ap (TypeSequence.F@{h} _ s) d).
Defined.

(** The initial point and its iterates may be viewed in a cumulative family at
    level t before forming the total space at h. *)
Definition iterate_initial_stage@{i j h t | i <= h, j <= t, t <= h} {X : Nat.Nat@{i} → Type@{j}} (s : ∏ n, X n → X (Nat.succ@{i} n))
  (a : X Nat.zero) (k : Nat.Nat@{i}) :
  iterate_stage@{i t h} s (Nat.zero,a) k = (k,iterate_from_zero@{i j} s a k).
Proof.
  elim k using Nat.Nat_rect.
  - exact (refl _).
  - intros n d. exact (ap (TypeSequence.F@{h} _ s) d).
Defined.
