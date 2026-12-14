(** * Sets, embeddings and monomorphisms *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/HSet.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export Decidability.
From HoTTM.Mathematics Require Import Propositions.

Definition sigma_is_set {A} {B : A → Type} (s : is_set A) (t : ∏ a, is_set (B a)) : is_set (∑ a, B a).
Proof.
  intros x y p q. apply (equiv_injective (sigma_eq_equiv x y)).
  exact (HProp.witness (sigma_prop {| HProp.carrier := _; HProp.witness := s x.1 y.1 |}
    (λ r ↦ {| HProp.carrier := Sig.lift B r x.2 y.2; HProp.witness := t y.1 _ _ |})) _ _).
Defined.

Definition loop_contraction (A : Type) := ∏ (x : A) (p : x = x), p = refl x.

Definition set_of_loop_contraction {A : Type} (k : loop_contraction A)
  (x y : A) (p q : x = y) : p = q.
Proof.
  revert q. elim p using eq_rect. clear x y p. intros x. intro q. exact ((k _ q)⁻¹%_eq).
Defined.

Definition set_equiv_loop_contraction (A : Type) :
  (∏ (x y : A) (p q : x = y), p = q) ≃ loop_contraction A.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ (h : ∏ (x y : A) (p q : x = y), p = q) (x : A) (p : x = x) ↦ h x x p (refl x);
             QuasiInvertibleMap.inverse := λ k ↦ set_of_loop_contraction k; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro h. rewrite <- (funext _ _). intro x. rewrite <- (funext _ _). intro y. exact ((Logic.HProp.witness (Logic.propositionality_prop _)) (h x y) _).
  - intro k. rewrite <- (funext _ _). intro x. rewrite <- (funext _ _). intro p.
    pose (c := equality_is_contractible (refl x, λ r ↦ (k x r)⁻¹%_eq) p (refl x)).
    exact ((c.2 _)⁻¹ · c.2 _)%_eq.
Defined.

Definition loop_contraction_unique (A : Type) (k l : loop_contraction A) : k = l.
Proof.
  rewrite <- (funext _ _). intro x. rewrite <- (funext _ _). intro p.
  pose (c := equality_is_contractible (refl x, λ q ↦ (k x q)⁻¹%_eq) p (refl x)).
  exact ((c.2 _)⁻¹ · c.2 _)%_eq.
Defined.

Definition loop_contraction_refl {A : Type} (k : loop_contraction A) (x : A) :
  k x (refl x) = refl (refl x) :=
  let c := equality_is_contractible (refl x, λ q ↦ (k x q)⁻¹%_eq) (refl x) (refl x) in
  ((c.2 _)⁻¹ · c.2 _)%_eq.

Definition set_of_reflexive_prop_relation {A : Type} (R : EndoRelation A)
  (r : ∏ x, R x x) (h : ∏ x y (s t : R x y), s = t) (f : ∏ x y, R x y → x = y) :
  ∏ (x y : A) (p q : x = y), p = q :=
  (λ c x ↦ based_collapsible_eq x (c x)) (λ x y ↦
    {| collapse := λ p : x = y ↦ f x y (transport (R x) p (r x));
       collapse_constant := λ p q ↦ ap (f x y) (h x y _ _) |}).

Definition reflexive_prop_relation_eq_equiv {A : Type} (R : EndoRelation A)
  (r : ∏ x, R x x) (h : ∏ x y (s t : R x y), s = t) (f : ∏ x y, R x y → x = y)
  (x y : A) : R x y ≃ (x = y) :=
  Logic.iff_hprop_eq_equiv {| HProp.carrier := R x y; HProp.witness := h x y |}
    {| HProp.carrier := x = y; HProp.witness := set_of_reflexive_prop_relation R r h f x y |}
    (f x y, λ p ↦ transport (R x) p (r x)).

Definition monic {A B : Type} (f : A → B) :=
  ∏ (T : Type) (s : ∏ (x y : T) (p q : x = y), p = q) (g h : T → A), f ∘ g = f ∘ h → g = h.

Definition embedding_injective {A B : Type} (f : A → B)
  (h : truncated_map (trunc_index_S minus_two) f) : injective f :=
  λ x y p ↦ ap (@Fiber.point A B f (f y)) (prop_of_eq_contr (h (f y))
    {| Fiber.point := x; Fiber.eq := p |} {| Fiber.point := y; Fiber.eq := refl (f y) |}).

Definition embedding_injective_refl {A B : Type} (f : A → B)
  (h : truncated_map (trunc_index_S minus_two) f) (x : A) :
  embedding_injective f h x x (refl (f x)) = refl x.
Proof.
  pose (s := @Fiber.Build_Fiber A B f (f x) x (refl (f x))).
  exact (ap (ap (@Fiber.point A B f (f x))) ((h (f x) s s).2 (refl s))).
Defined.

Definition injective_embedding_set {A B : Type} (f : A → B) (i : injective f)
  (set_B : ∏ (x y : B) (p q : x = y), p = q) : truncated_map (trunc_index_S minus_two) f.
Proof.
  intro b. apply equality_is_contractible_of_prop. intros [x p] [y q].
  apply (Equiv.inverse (Fiber.eq_equiv _ _)). exact (i x y (p · q⁻¹)%_eq, set_B _ _ _ _).
Defined.

Definition injective_monic {A B : Type} (f : A → B) (h : injective f) : monic f :=
  λ T _ g k p ↦ funext_equiv _ _ (λ t ↦ h _ _ (happly p t)).

Definition monic_injective {A B : Type} (f : A → B) (m : monic f) : injective f :=
  λ x y p ↦ happly (m 1 (λ u v p q ↦ (((equality_is_contractible one_contr u v).2 p)⁻¹ · (equality_is_contractible one_contr u v).2 q)%_eq) (λ _ ↦ x) (λ _ ↦ y) (funext_equiv _ _ (λ _ ↦ p))) One.pt.
