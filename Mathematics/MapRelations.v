(** * Maps, implications and pointwise relations *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Overture.v, theories/Basics/Iff.v, theories/Basics/Classes.v, theories/Basics/Predicate.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM Require Export Foundation.

(** ** Maps and pointwise equalities *)

Definition flip {A B : Type} {C : A → B → Type} (f : ∏ x y, C x y) :=
  λ (y : B) (x : A) ↦ f x y.

Definition pt_eq_concat {A : Type} {P : A → Type} {f g h : ∏ x, P x}
  (r : f ∼ g) (s : g ∼ h) : f ∼ h := λ x ↦ (r x · s x)%_eq.

Definition ap_both {A B : Type} {f g : A → B} (h : f = g)
  {x y : A} (p : x = y) : f x = g y := (happly h x · ap g p)%_eq.

(** ** Logical equivalence *)

Definition iff_refl (A : Type) : A ↔ A := (id A, id A).

Definition iff_inverse {A B : Type} (p : A ↔ B) : B ↔ A := (p.2, p.1).

Definition iff_compose {A B C : Type} (p : A ↔ B) (q : B ↔ C) : A ↔ C :=
  (q.1 ∘ p.1, p.2 ∘ q.2).

Definition iff_equiv {A B : Type} (e : A ≃ B) : A ↔ B := (Equiv.map e, Equiv.inverse e).

Definition iff_contradiction (A : Type) : (A × (A → 0)) ↔ 0 :=
  (λ (p : A × (A → 0)) ↦ p.2 p.1, λ z : 0 ↦ match z with end).

(** ** Relations on maps *)

Definition pointwise {A : Type} {B : A → Type} (R : ∏ x, B x → B x → Type)
  (f g : ∏ x, B x) := ∏ x, R x (f x) (g x).

Definition pointwise_refl {A : Type} {B : A → Type} (R : ∏ x, B x → B x → Type)
  (r : ∏ x, ∏ y, R x y y) : ∏ f, pointwise R f f := λ f x ↦ r x (f x).

Definition pointwise_trans {A : Type} {B : A → Type} (R : ∏ x, B x → B x → Type)
  (r : ∏ x, ∏ y z w, R x y z → R x z w → R x y w) : ∏ f g h, pointwise R f g → pointwise R g h → pointwise R f h :=
  λ f g h p q x ↦ r x _ _ _ (p x) (q x).

Definition pointwise_sym {A : Type} {B : A → Type} (R : ∏ x, B x → B x → Type)
  (r : ∏ x, ∏ y z, R x y z → R x z y) : ∏ f g, pointwise R f g → pointwise R g f := λ f g h x ↦ r x _ _ (h x).

Definition pointwise_precomp {A X : Type} {B : A → Type} (R : ∏ a, B a → B a → Type)
  (f : X → A) {g h : ∏ a, B a} (p : pointwise R g h) :
  ∏ x, R (f x) (g (f x)) (h (f x)) := λ x ↦ p (f x).

Definition pointwise_move_right {A B C : Type} (R : EndoRelation C) (e : A ≃ B)
  (P : B → C) (Q : A → C) (h : ∏ b, R (P b) (Q (Equiv.inverse e b))) :
  ∏ a, R (P (e a)) (Q a) :=
  λ a ↦ transport (λ x ↦ R (P (e a)) (Q x)) (Equiv.unit e a)⁻¹%_eq (h (e a)).

Definition pointwise_move_left {A B C : Type} (R : EndoRelation C) (e : A ≃ B)
  (P : A → C) (Q : B → C) (h : ∏ b, R (P (Equiv.inverse e b)) (Q b)) :
  ∏ a, R (P a) (Q (e a)) :=
  pointwise_move_right (flip R) e Q P h.

Definition injective {A B : Type} (f : A → B) := ∏ x y, f x = f y → x = y.

Definition injective_neq {A B : Type} {f : A → B} (h : injective f) {x y : A} :
  ((x = y) → 0) → (f x = f y) → 0 := λ n p ↦ n (h x y p).

Definition injective_id (A : Type) : injective (id A) := λ x y p ↦ p.

Definition injective_compose {A B C : Type} {f : A → B} {g : B → C}
  (h : injective f) (k : injective g) : injective (g ∘ f) := λ x y p ↦ h x y (k _ _ p).

Definition injective_cancel {A B C : Type} {f : A → B} (g : B → C)
  (h : injective (g ∘ f)) : injective f := λ x y p ↦ h x y (ap g p).

(** ** Predicates *)

Definition pred_eq {A : Type} (P Q : A → Type) := ∏ x, P x ↔ Q x.

Definition pred_subset {A : Type} (P Q : A → Type) := ∏ x, P x → Q x.

Definition pred_subset_antisymm {A : Type} {P Q : A → Type}
  (f : pred_subset P Q) (g : pred_subset Q P) : pred_eq P Q := λ x ↦ (f x, g x).

Definition pred_subset_postcomp {A : Type} {P Q : A → Type} (F : Type → Type)
  (f : ∏ X Y, (X → Y) → F X → F Y) (h : pred_subset P Q) :
  pred_subset (F ∘ P) (F ∘ Q) := λ x ↦ f _ _ (h x).

Definition pred_and {A : Type} (P Q : A → Type) (x : A) := P x × Q x.

Definition pred_or {A : Type} (P Q : A → Type) (x : A) := P x + Q x.

Definition pred_and_is_meet {A : Type} {P Q R : A → Type}
  (p : pred_subset R P) (q : pred_subset R Q) : pred_subset R (pred_and P Q) :=
  λ a r ↦ (p a r, q a r).

Definition pred_and_comm {A : Type} (P Q : A → Type) : pred_eq (pred_and P Q) (pred_and Q P) :=
  λ a ↦ (λ s : P a × Q a ↦ (s.2, s.1), λ s : Q a × P a ↦ (s.2, s.1)).

Definition pred_or_is_join {A : Type} {P Q R : A → Type}
  (p : pred_subset P R) (q : pred_subset Q R) : pred_subset (pred_or P Q) R :=
  λ a s ↦ match s with Sum.inl u => p a u | Sum.inr v => q a v end.

Definition pred_or_comm {A : Type} (P Q : A → Type) : pred_eq (pred_or P Q) (pred_or Q P) :=
  λ a ↦ (λ s ↦ match s with Sum.inl u => Sum.inr u | Sum.inr v => Sum.inl v end,
         λ s ↦ match s with Sum.inl v => Sum.inr v | Sum.inr u => Sum.inl u end).

Definition pred_and_unit_l {A : Type} (P : A → Type) : pred_eq (pred_and (λ _ ↦ 1) P) P :=
  λ a ↦ (@Sig.pr2 1 (λ _ ↦ P a), λ u ↦ (One.pt, u)).

Definition pred_and_unit_r {A : Type} (P : A → Type) : pred_eq (pred_and P (λ _ ↦ 1)) P :=
  λ a ↦ (@Sig.pr1 (P a) (λ _ ↦ 1), λ u ↦ (u, One.pt)).
