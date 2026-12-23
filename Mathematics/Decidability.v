(** * Decidability, stability and Hedberg's theorem *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Decidable.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export TruncationLevels.

Definition decidable (A : Type) := A + (A → 0).

Definition decidable_prop_unique {A : Type} (h : ∏ x y : A, x = y) :
  ∏ d e : decidable A, d = e.
Proof.
  intros d e. elim d using Sum.Sum_rect.
  - intro a. elim e using Sum.Sum_rect.
    + intro b. exact (ap Sum.inl (h a b)).
    + intro n. elim (n a) using Zero_rect.
  - intro n. elim e using Sum.Sum_rect.
    + intro b. elim (n b) using Zero_rect.
    + intro m. apply (ap (@Sum.inr A (A → 0))).
      exact (funext_equiv n m (λ a ↦ Zero_rect (λ _ ↦ n a = m a) (n a))).
Defined.

Definition stable (A : Type) := ((A → 0) → 0) → A.

Definition stable_decidable {A : Type} (d : decidable A) : stable A.
Proof.
  revert d. intros [a|n].
  - exact (λ _ ↦ a).
  - exact (λ k ↦ match k n with end).
Defined.

Definition stable_negation (A : Type) : stable (A → 0) := λ h a ↦ h (λ n ↦ n a).

Definition stable_under_iff {A B : Type} (p : A ↔ B) (s : stable A) : stable B :=
  λ k ↦ p.1 (s (λ n ↦ k (λ b ↦ n (p.2 b)))).

Definition decidable_under_iff {A B : Type} (p : A ↔ B) (d : decidable A) : decidable B :=
  match d with Sum.inl a => Sum.inl (p.1 a) | Sum.inr n => Sum.inr (λ b ↦ n (p.2 b)) end.

Definition decidable_eq_under_equiv {A B : Type} (e : A ≃ B)
  (d : ∏ x y : A, decidable (x = y)) (u v : B) : decidable (u = v) :=
  decidable_under_iff (iff_equiv (equiv_inverse (equiv_ap_equiv (equiv_inverse e) u v))) (d _ _).

Definition weakly_constant {A B : Type} (f : A → B) := ∏ x y, f x = f y.

Prod Inductive Collapsible (A : Type) := {
  collapse : A → A;
  collapse_constant : weakly_constant collapse
}.
Export Collapsible (Collapsible(..), collapse_pred).
Notation collapse := Collapsible.collapse (only parsing).
Notation collapse_constant := Collapsible.collapse_constant (only parsing).
Arguments collapse {A} _.
Arguments collapse_constant {A} _.

Definition based_collapsible_eq {A : Type} (x : A) (c : ∏ y, Collapsible (x = y))
  (y : A) (p q : x = y) : p = q.
Proof.
  pose (normalize := λ (z : A) (r : x = z) ↦ ((collapse (c x) (refl x))⁻¹ · collapse (c z) r)%_eq).
  assert (eta : ∏ z (r : x = z), normalize z r = r).
  { apply (eq_dom_rect x). exact (Eq.linv _). }
  exact ((eta y p)⁻¹ · lwhisker _ (collapse_constant (c y) p q) · eta y q)%_eq.
Defined.

Definition collapsible_decidable {A : Type} (d : decidable A) : Collapsible A.
Proof.
  elim d using Sum.Sum_rect > [ intro a | intro n ].
  - exact Collapsible.literal {| collapse := λ _ ↦ a; collapse_constant := λ x y ↦ refl a |}.
  - exact Collapsible.literal {| collapse := id A; collapse_constant := λ x y ↦ match n x with end |}.
Defined.

(** Normalize each path by its value at reflexivity. The resulting
    endomap is pointwise the identity by based path induction. *)

Definition based_decisions_unique {A : Type} (x : A) (d k : ∏ y : A, decidable (x = y)) : d = k :=
  funext_equiv _ _ (λ y ↦ decidable_prop_unique (based_collapsible_eq x (λ z ↦ collapsible_decidable (d z)) y)
                  (d y) (k y)).

Definition hedberg {A : Type} (d : ∏ x y : A, decidable (x = y)) :
  ∏ x y : A, ∏ p q : x = y, p = q :=
  (λ c x ↦ based_collapsible_eq x (c x)) (λ x y ↦ collapsible_decidable (d x y)).

Definition decidable_refl {A : Type} (d : ∏ x y : A, decidable (x = y)) (x : A) :
  d x x = Sum.inl (refl x).
Proof.
  elim (d x x) using Sum.Sum_rect > [ intro p | intro n ].
  - exact (ap (@Sum.inl _ _) (hedberg d x x p (refl x))).
  - elim (n (refl x)) using Zero_rect.
Defined.

Definition decidable_eq_unique {A : Type} (d k : ∏ x y : A, decidable (x = y)) : d = k :=
  funext_equiv _ _ (λ x ↦ funext_equiv _ _ (λ y ↦ decidable_prop_unique (hedberg d x y) (d x y) (k x y))).

Definition neg_product_decidable {A B : Type} (d : decidable A) :
  ((A × B) → 0) ↔ ((A → 0) + (B → 0)).
Proof.
  refine '(_, _).
  - intro n. elim d using Sum.Sum_rect > [ intro a | intro k ].
    + exact (Sum.inr (λ b ↦ n (a, b))).
    + exact (Sum.inl k).
  - intros [n|n] s.
    + exact (n s.1).
    + exact (n s.2).
Defined.
