(** * Sequential colimits and iteration *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Sequential.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Foundation Require Import Sequential.

Definition colimit_maps_to_prop@{i j h +} {X : Nat.Nat@{i} → Type@{j}} (step : ∏ n, X n → X (Nat.succ@{i} n))
  (P : Type) (prop : ∏ u v : P, u = v) : (colimit@{h} X step → P) ≃ (∏ n, X n → P) :=
  qinvmap_to_equiv {| qim_map := λ f n x ↦ f (@incl@{h} X step n x);
    qim_inv := λ d ↦ @rect@{h _ _} X step (λ _ ↦ P) d (λ n x ↦ prop _ _);
    qim_unit := λ f ↦ funext_equiv _ _ (λ z ↦ prop _ _); qim_counit := λ d ↦ refl d |}.

Fixpoint iterate_from_zero@{i j |} {X : Nat.Nat@{i} → Type@{j}}
  (s : ∏ n, X n → X (Nat.succ@{i} n)) (a : X Nat.zero) (k : Nat.Nat@{i}) : X k :=
  match k with Nat.zero => a | Nat.succ n => s n (iterate_from_zero s a n) end.

Fixpoint iterate_stage@{i j h | i <= h, j <= h} {X : Nat.Nat@{i} → Type@{j}}
  (s : ∏ n, X n → X (Nat.succ@{i} n)) (p : Sig.Sig@{h} Nat.Nat@{i} X) (k : Nat.Nat@{i}) : Sig.Sig@{h} Nat.Nat@{i} X :=
  match k with Nat.zero => p | Nat.succ n => Sequential.next@{h} _ s (iterate_stage s p n) end.

Definition iterate_stage_succ@{i j h | i <= h, j <= h} {X : Nat.Nat@{i} → Type@{j}} (s : ∏ n, X n → X (Nat.succ@{i} n))
  (p : Sig.Sig@{h} Nat.Nat@{i} X) (k : Nat.Nat@{i}) :
  iterate_stage@{i j h} s (Sequential.next@{h} _ s p) k = iterate_stage@{i j h} s p (Nat.succ@{i} k).
Proof.
  elim k using Nat.Nat_rect.
  - exact (refl _).
  - intros n d. exact (ap (Sequential.next@{h} _ s) d).
Defined.

(** The initial point and its iterates may be viewed in a cumulative family at
    level t before forming the total space at h. *)
Definition iterate_initial_stage@{i j h t | i <= h, j <= t, t <= h} {X : Nat.Nat@{i} → Type@{j}} (s : ∏ n, X n → X (Nat.succ@{i} n))
  (a : X Nat.zero) (k : Nat.Nat@{i}) :
  iterate_stage@{i t h} s (Nat.zero,a) k = (k,iterate_from_zero@{i j} s a k).
Proof.
  elim k using Nat.Nat_rect.
  - exact (refl _).
  - intros n d. exact (ap (Sequential.next@{h} _ s) d).
Defined.
