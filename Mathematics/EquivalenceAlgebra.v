(** * Contractible types and the algebra of equivalences *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Contractible.v, theories/Basics/Equivalences.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export HigherEquality.

(** ** Contractible types *)

Definition one_contr : is_contractible 1.
Proof.
  refine '(One.pt, _). intro x. elim x using One.One_rect.
  exact (refl One.pt).
Defined.

Definition equality_is_contractible {A : Type} (c : is_contractible A) (x y : A) : is_contractible (x = y) :=
  let d := @equality_in_contractible_type (Build_ContractibleType A c.1 c.2) x y in (ContractibleType.center d, ContractibleType.contraction d).

Definition equalities_to_point_are_contractible {A : Type} (x : A) : is_contractible (∑ y : A, y = x).
Proof.
  refine '(@Sig.pair _ _ (@Sig.pair A (λ y ↦ y = x) x (refl x)) _).
  intro w. elim w using Sig.Sig_rect. intros y p.
  revert p. intros [a]. exact (refl (a, refl a)).
Defined.

Definition based_contraction_projection {A : Type} {x y z : A} (p : x = y) (q : x = z) :
  let h := ContractibleType.contraction (Equivalence.based_equalities_are_contractible x) in
  ap (@Sig.pr1 A (λ a ↦ x = a)) ((h (y, p))⁻¹ · h (z, q))%_eq = (p⁻¹ · q)%_eq.
Proof.
  revert z q.
  elim p using eq_rect.
  clear x y p.
  intros x.
  intros z q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition ending_contraction_projection {A : Type} {x y z : A} (p : y = x) (q : z = x) :
  let h := (equalities_to_point_are_contractible x).2 in
  ap (@Sig.pr1 A (λ a ↦ a = x)) ((h (y, p))⁻¹ · h (z, q))%_eq = (p · q⁻¹)%_eq.
Proof.
  revert y x p z q. intros lhs rhs [x]. clear lhs rhs.
  intros z q.
  revert z x q. intros lhs rhs [x]. clear lhs rhs.
  exact (refl _).
Defined.

Definition based_projection {A : Type} {x y : A} (p : x = y) :
  ap (@Sig.pr1 A (λ z ↦ x = z)) (ContractibleType.contraction (Equivalence.based_equalities_are_contractible x) (y, p)) = p.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition ending_projection {A : Type} {x y : A} (p : y = x) :
  ap (@Sig.pr1 A (λ z ↦ z = x)) ((equalities_to_point_are_contractible x).2 (y, p)) = p⁻¹%_eq.
Proof.
  revert y x p. intros lhs rhs [x]. clear lhs rhs. exact (refl _).
Defined.

Definition change_center {A : Type} (c : is_contractible A) (x : A) : is_contractible A :=
  (x, λ y ↦ ((c.2 x)⁻¹ · c.2 y)%_eq).

(** ** Equivalences of maps *)

Definition transport_equiv {A : Type} (P : A → Type) {x y : A} (p : x = y) : P x ≃ P y :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := @transport A P _ _ p; QuasiInvertibleMap.inverse := @transport A P _ _ p⁻¹%_eq;
    QuasiInvertibleMap.unit := λ b ↦ (transport_unit P p b)⁻¹%_eq; QuasiInvertibleMap.counit := transport_counit P p |}.

Definition transport_section_equiv {A : Type} (B : A → Type) (C : ∏ x, B x → Type)
  {x y : A} (p : x = y) (b : B x) : C x b ≃ C y (transport B p b).
Proof.
  revert x y p b. intros x y [a] b. exact (id_equiv (C a b)).
Defined.

Definition transport_over_lift_equiv {A : Type} (B : A → Type) (C : ∏ x, B x → Type)
  {x y : A} (p : x = y) {b : B x} {c : B y} (q : transport B p b = c) : C x b ≃ C y c :=
  equiv_compose (transport_section_equiv B C p b) (transport_equiv (C y) q).

Definition equiv_of_homotopy {A B : Type} (e : A ≃ B) (g : A → B) (h : e ∼ g) : A ≃ B :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := g; QuasiInvertibleMap.inverse := Equiv.inverse e;
    QuasiInvertibleMap.unit := λ x ↦ (Equiv.unit e x · ap (Equiv.inverse e) (h x))%_eq;
    QuasiInvertibleMap.counit := λ y ↦ ((h (Equiv.inverse e y))⁻¹ · Equiv.counit e y)%_eq |}.

Definition equiv_replace_maps {A B : Type} (e : A ≃ B) (f : A → B) (g : B → A)
  (h : f ∼ Equiv.map e) (k : g ∼ Equiv.inverse e) : A ≃ B :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inverse := g;
    QuasiInvertibleMap.unit := λ x ↦ (Equiv.unit e x · (k (e x))⁻¹ · ap g (h x)⁻¹%_eq)%_eq;
    QuasiInvertibleMap.counit := λ y ↦ (ap f (k y) · h (Equiv.inverse e y) · Equiv.counit e y)%_eq |}.

Definition equiv_involution {A : Type} (f : A → A) (h : ∏ x, f (f x) = x) : A ≃ A :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inverse := f; QuasiInvertibleMap.unit := λ x ↦ (h x)⁻¹%_eq; QuasiInvertibleMap.counit := h |}.

Definition equiv_move_left {A B : Type} (e : A ≃ B) {a : A} {b : B} :
  (e a = b) ↔ (a = Equiv.inverse e b) :=
  (λ p ↦ (Equiv.unit e a · ap (Equiv.inverse e) p)%_eq,
   λ q ↦ (ap (Equiv.map e) q · Equiv.counit e b)%_eq).

Definition equiv_move_right {A B : Type} (e : A ≃ B) {a : A} {b : B} :
  (Equiv.inverse e b = a) ↔ (b = e a) :=
  (λ p ↦ ((Equiv.counit e b)⁻¹ · ap (Equiv.map e) p)%_eq,
   λ q ↦ (ap (Equiv.inverse e) q · (Equiv.unit e a)⁻¹)%_eq).

Definition equiv_contr_contr@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}}
  (c : is_contractible A) (d : is_contractible B) : Equiv@{i j k} A B.
Proof.
  refine '{| Equiv.map := λ _ ↦ d.1; Equiv.inverse := λ _ ↦ c.1;
             Equiv.unit := λ x ↦ (c.2 x)⁻¹%_eq; Equiv.counit := d.2; Equiv.right_coherence := _ |}.
  intro x. pose (h := equality_is_contractible d d.1 d.1). exact ((h.2 _)⁻¹ · h.2 _)%_eq.
Defined.

Definition equiv_precompose {A B : Type} (e : A ≃ B) (C : Type) : (B → C) ≃ (A → C) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := λ f ↦ f ∘ Equiv.map e; QuasiInvertibleMap.inverse := λ g ↦ g ∘ Equiv.inverse e;
    QuasiInvertibleMap.unit := λ f ↦ funext_equiv _ _ (λ y ↦ (ap f (Equiv.counit e y))⁻¹%_eq);
    QuasiInvertibleMap.counit := λ g ↦ funext_equiv _ _ (λ x ↦ (ap g (Equiv.unit e x))⁻¹%_eq) |}.

Definition equiv_of_precomposition {A B : Type} (f : A → B)
  (h : is_equiv (λ g : B → A ↦ g ∘ f)) (k : is_equiv (λ g : B → B ↦ g ∘ f)) : A ≃ B.
Proof.
  pose (g := HalfAdjointEquivalence.inverse _ h (id A)).
  pose (p := HalfAdjointEquivalence.counit _ h (id A)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inverse := g;
    QuasiInvertibleMap.unit := λ x ↦ (happly p x)⁻¹%_eq; QuasiInvertibleMap.counit := _ |}.
  apply happly. apply (equiv_injective (equiv_sigma_isequiv _ _ (_, k))).
  exact (ap (λ v : A → A ↦ f ∘ v) p).
Defined.

Definition equiv_of_postcomposition {A B : Type} (f : A → B)
  (h : is_equiv (λ g : A → A ↦ f ∘ g)) (k : is_equiv (λ g : B → A ↦ f ∘ g)) : A ≃ B.
Proof.
  pose (g := HalfAdjointEquivalence.inverse _ k (id B)).
  pose (p := HalfAdjointEquivalence.counit _ k (id B)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inverse := g;
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := happly p |}.
  intro x. apply Eq.inv. refine '(@happly A (λ _ ↦ A) (g ∘ f) (id A) _ x).
  apply (equiv_injective (equiv_sigma_isequiv _ _ (_, h))).
  exact (ap (λ v : B → B ↦ v ∘ f) p).
Defined.

Definition inverse_homotopy {A B : Type} (e d : A ≃ B) (h : Equiv.map e ∼ Equiv.map d) :
  Equiv.inverse d ∼ Equiv.inverse e :=
  λ b ↦ (Equiv.unit e (Equiv.inverse d b) · ap (Equiv.inverse e) (h (Equiv.inverse d b) · Equiv.counit d b)%_eq)%_eq.

Definition equiv_cancel_right {A B C : Type} (e : A ≃ B) (g : B → C)
  (h : is_equiv (g ∘ Equiv.map e)) : B ≃ C :=
  equiv_of_homotopy (equiv_compose (equiv_inverse e)
    (equiv_sigma_isequiv A C (g ∘ Equiv.map e, h))) g (λ b ↦ ap g (Equiv.counit e b)).

Definition equiv_cancel_left {A B C : Type} (f : A → B) (e : B ≃ C)
  (h : is_equiv (Equiv.map e ∘ f)) : A ≃ B :=
  equiv_of_homotopy (equiv_compose (equiv_sigma_isequiv A C (Equiv.map e ∘ f, h))
    (equiv_inverse e)) f (λ a ↦ (Equiv.unit e (f a))⁻¹%_eq).
