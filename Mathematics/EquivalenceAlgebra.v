(** * Contractible types and the algebra of equivalences *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/Contractible.v, theories/Basics/Equivalences.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export HigherEquality.

(** ** Contractible types *)

Definition one_contr : contr_pred 1.
Proof.
  refine '(One.pt, _). intro x. elim x using One.One_rect.
  exact (refl One.pt).
Defined.

Definition paths_contr {A : Type} (c : contr_pred A) (x y : A) : contr_pred (x = y) :=
  let d := @eq_in_contr (Build_Contr A c.1 c.2) x y in (contr_base d, iscontr d).

Definition ending_paths_contr {A : Type} (x : A) : contr_pred (∑ y : A, y = x).
Proof.
  refine '(@Sig.pair _ _ (@Sig.pair A (λ y ↦ y = x) x (refl x)) _).
  intro w. elim w using Sig.Sig_rect. intros y p.
  revert p. intros [a]. exact (refl (a, refl a)).
Defined.

Definition based_contraction_projection {A : Type} {x y z : A} (p : x = y) (q : x = z) :
  let h := iscontr (Equivalence.based_path_contr x) in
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
  let h := (ending_paths_contr x).2 in
  ap (@Sig.pr1 A (λ a ↦ a = x)) ((h (y, p))⁻¹ · h (z, q))%_eq = (p · q⁻¹)%_eq.
Proof.
  revert y x p z q. intros lhs rhs [x]. clear lhs rhs.
  intros z q.
  revert z x q. intros lhs rhs [x]. clear lhs rhs.
  exact (refl _).
Defined.

Definition based_projection {A : Type} {x y : A} (p : x = y) :
  ap (@Sig.pr1 A (λ z ↦ x = z)) (iscontr (Equivalence.based_path_contr x) (y, p)) = p.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition ending_projection {A : Type} {x y : A} (p : y = x) :
  ap (@Sig.pr1 A (λ z ↦ z = x)) ((ending_paths_contr x).2 (y, p)) = p⁻¹%_eq.
Proof.
  revert y x p. intros lhs rhs [x]. clear lhs rhs. exact (refl _).
Defined.

Definition change_center {A : Type} (c : contr_pred A) (x : A) : contr_pred A :=
  (x, λ y ↦ ((c.2 x)⁻¹ · c.2 y)%_eq).

(** ** Equivalences of maps *)

Definition transport_equiv {A : Type} (P : A → Type) {x y : A} (p : x = y) : P x ≃ P y :=
  qinvmap_to_equiv {| QuasiInvertibleMap.map := @transport A P _ _ p; QuasiInvertibleMap.inv := @transport A P _ _ p⁻¹%_eq;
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
  qinvmap_to_equiv {| QuasiInvertibleMap.map := g; QuasiInvertibleMap.inv := eqvInv e;
    QuasiInvertibleMap.unit := λ x ↦ (eqvUnit e x · ap (eqvInv e) (h x))%_eq;
    QuasiInvertibleMap.counit := λ y ↦ ((h (eqvInv e y))⁻¹ · eqvCounit e y)%_eq |}.

Definition equiv_replace_maps {A B : Type} (e : A ≃ B) (f : A → B) (g : B → A)
  (h : f ∼ eqv e) (k : g ∼ eqvInv e) : A ≃ B :=
  qinvmap_to_equiv {| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inv := g;
    QuasiInvertibleMap.unit := λ x ↦ (eqvUnit e x · (k (e x))⁻¹ · ap g (h x)⁻¹%_eq)%_eq;
    QuasiInvertibleMap.counit := λ y ↦ (ap f (k y) · h (eqvInv e y) · eqvCounit e y)%_eq |}.

Definition equiv_involution {A : Type} (f : A → A) (h : ∏ x, f (f x) = x) : A ≃ A :=
  qinvmap_to_equiv {| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inv := f; QuasiInvertibleMap.unit := λ x ↦ (h x)⁻¹%_eq; QuasiInvertibleMap.counit := h |}.

Definition equiv_move_left {A B : Type} (e : A ≃ B) {a : A} {b : B} :
  (e a = b) ↔ (a = eqvInv e b) :=
  (λ p ↦ (eqvUnit e a · ap (eqvInv e) p)%_eq,
   λ q ↦ (ap (eqv e) q · eqvCounit e b)%_eq).

Definition equiv_move_right {A B : Type} (e : A ≃ B) {a : A} {b : B} :
  (eqvInv e b = a) ↔ (b = e a) :=
  (λ p ↦ ((eqvCounit e b)⁻¹ · ap (eqv e) p)%_eq,
   λ q ↦ (ap (eqvInv e) q · (eqvUnit e a)⁻¹)%_eq).

Definition equiv_contr_contr@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}}
  (c : contr_pred A) (d : contr_pred B) : Equiv@{i j k} A B.
Proof.
  refine '{| eqv := λ _ ↦ d.1; eqvInv := λ _ ↦ c.1;
             eqvUnit := λ x ↦ (c.2 x)⁻¹%_eq; eqvCounit := d.2; eqvRCoh := _ |}.
  intro x. pose (h := paths_contr d d.1 d.1). exact ((h.2 _)⁻¹ · h.2 _)%_eq.
Defined.

Definition equiv_precompose {A B : Type} (e : A ≃ B) (C : Type) : (B → C) ≃ (A → C) :=
  qinvmap_to_equiv {| QuasiInvertibleMap.map := λ f ↦ f ∘ eqv e; QuasiInvertibleMap.inv := λ g ↦ g ∘ eqvInv e;
    QuasiInvertibleMap.unit := λ f ↦ funext_equiv _ _ (λ y ↦ (ap f (eqvCounit e y))⁻¹%_eq);
    QuasiInvertibleMap.counit := λ g ↦ funext_equiv _ _ (λ x ↦ (ap g (eqvUnit e x))⁻¹%_eq) |}.

Definition equiv_of_precomposition {A B : Type} (f : A → B)
  (h : isequiv (λ g : B → A ↦ g ∘ f)) (k : isequiv (λ g : B → B ↦ g ∘ f)) : A ≃ B.
Proof.
  pose (g := haeinv _ h (id A)).
  pose (p := ishae_rinv _ h (id A)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inv := g;
    QuasiInvertibleMap.unit := λ x ↦ (happly p x)⁻¹%_eq; QuasiInvertibleMap.counit := _ |}.
  apply happly. apply (equiv_injective (equiv_sigma_isequiv _ _ (_, k))).
  exact (ap (λ v : A → A ↦ f ∘ v) p).
Defined.

Definition equiv_of_postcomposition {A B : Type} (f : A → B)
  (h : isequiv (λ g : A → A ↦ f ∘ g)) (k : isequiv (λ g : B → A ↦ f ∘ g)) : A ≃ B.
Proof.
  pose (g := haeinv _ k (id B)).
  pose (p := ishae_rinv _ k (id B)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := f; QuasiInvertibleMap.inv := g;
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := happly p |}.
  intro x. apply Eq.inv. refine '(@happly A (λ _ ↦ A) (g ∘ f) (id A) _ x).
  apply (equiv_injective (equiv_sigma_isequiv _ _ (_, h))).
  exact (ap (λ v : B → B ↦ v ∘ f) p).
Defined.

Definition inverse_homotopy {A B : Type} (e d : A ≃ B) (h : eqv e ∼ eqv d) :
  eqvInv d ∼ eqvInv e :=
  λ b ↦ (eqvUnit e (eqvInv d b) · ap (eqvInv e) (h (eqvInv d b) · eqvCounit d b)%_eq)%_eq.

Definition equiv_cancel_right {A B C : Type} (e : A ≃ B) (g : B → C)
  (h : isequiv (g ∘ eqv e)) : B ≃ C :=
  equiv_of_homotopy (equiv_compose (equiv_inverse e)
    (equiv_sigma_isequiv A C (g ∘ eqv e, h))) g (λ b ↦ ap g (eqvCounit e b)).

Definition equiv_cancel_left {A B C : Type} (f : A → B) (e : B ≃ C)
  (h : isequiv (eqv e ∘ f)) : A ≃ B :=
  equiv_of_homotopy (equiv_compose (equiv_sigma_isequiv A C (eqv e ∘ f, h))
    (equiv_inverse e)) f (λ a ↦ (eqvUnit e (f a))⁻¹%_eq).
