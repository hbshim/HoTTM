(** * Mapping out of pushouts and descent *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Pushout.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Foundation Require Import HigherInductives.
From HoTTM.Mathematics Require Import IdentityFamilies.
From HoTTM.Mathematics Require UnivalentFamilies.
From HoTTM.Infra Require Import Predicates.

Definition push {A B C} {f : C → A} {g : C → B} (s : A + B) : Pushout A B C f g :=
  match s with Sum.inl a => pushl a | Sum.inr b => pushr b end.

Definition restrict_pushout_map {A B C P} {f : C → A} {g : C → B} (h : Pushout A B C f g → P) :
  ∑ d : (A → P) × (B → P), ∏ c, d.1 (f c)=d.2 (g c) :=
  ((λ a ↦ h (pushl a), λ b ↦ h (pushr b)),λ c ↦ ap h (pushout_eq_cocone c)).

Definition pushout_rec_eta {A B C P} {f : C → A} {g : C → B} (h : Pushout A B C f g → P) :
  Pushout_rec P (λ a ↦ h (pushl a)) (λ b ↦ h (pushr b)) (λ c ↦ ap h (pushout_eq_cocone c)) ∼ h.
Proof.
  unfold homotopy. refine '(Pushout_rect (λ z ↦ _=_) (λ _ ↦ refl _) (λ _ ↦ refl _) _).
  intro c. apply (eqv (lift_eq_between_maps_boundary _ _ _)).
  exact (Eq.unit _ · (Pushout_rec_beta_pushout_eq_cocone P _ _ _ c)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition pushout_maps_equiv {A B C} (f : C → A) (g : C → B) (P : Type) :
  (∑ d : (A → P) × (B → P), ∏ c, d.1 (f c)=d.2 (g c)) ≃ (Pushout A B C f g → P).
Proof.
  apply qinvmap_to_equiv.
  refine '{| qim_map := λ d ↦ Pushout_rec P d.1.1 d.1.2 d.2; qim_inv := restrict_pushout_map; qim_unit := _;
    qim_counit := λ h ↦ funext_equiv _ _ (pushout_rec_eta h) |}.
  intros [[k l] d]. apply (eqvInv (equiv_sig_eq _ _)). refine '(@Sig.pair _ _ (refl _) _).
  exact ((funext_equiv _ _ (Pushout_rec_beta_pushout_eq_cocone P k l d))⁻¹%_eq).
Defined.

Definition swap_pushout {A B C} (f : C → A) (g : C → B) : Pushout A B C f g → Pushout B A C g f :=
  Pushout_rec _ pushr pushl (λ c ↦ (pushout_eq_cocone c)⁻¹%_eq).

Definition swap_pushout_involution {A B C} (f : C → A) (g : C → B) :
  swap_pushout g f ∘ swap_pushout f g ∼ id _.
Proof.
  unfold homotopy. refine '(Pushout_rect (λ z ↦ _=_) (λ _ ↦ refl _) (λ _ ↦ refl _) _).
  intro c. apply (eqv (lift_eq_between_maps_boundary (f:=swap_pushout g f ∘ swap_pushout f g)
    (g:=id (Pushout A B C f g)) _ _ _)). apply Eq.inv.
  exact ((Eq.counit _)⁻¹ · ap_compose (swap_pushout f g) (swap_pushout g f) _ ·
    ap (ap (swap_pushout g f)) (Pushout_rec_beta_pushout_eq_cocone _ _ _ _ c) · ap_inv (swap_pushout g f) _ ·
    ap Eq.inv (Pushout_rec_beta_pushout_eq_cocone _ _ _ _ c) · Eq.invol _ · (ap_id _)⁻¹ · (Eq.unit _)⁻¹)%_eq.
Defined.

Definition pushout_swap_equiv {A B C} (f : C → A) (g : C → B) : Pushout A B C f g ≃ Pushout B A C g f :=
  qinvmap_to_equiv {| qim_map := swap_pushout f g; qim_inv := swap_pushout g f;
    qim_unit := λ z ↦ (swap_pushout_involution f g z)⁻¹%_eq; qim_counit := swap_pushout_involution g f |}.

Prod Inductive PushoutDescent {A B C : Type} {f : C → A} {g : C → B} := {
  left_family : A → Type;
  right_family : B → Type;
  overlap_equiv : ∏ a : C, left_family (f a) ≃ right_family (g a)
}.
Include PushoutDescent.

Definition pushout_family {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) : Pushout A B C f g → Type :=
  @Pushout_rec A B C f g Type (left_family d) (right_family d) (λ a ↦ ua (overlap_equiv d a)).

Definition restrict_pushout_family {A B C : Type} {f : C → A} {g : C → B} (P : Pushout A B C f g → Type) : @PushoutDescent A B C f g :=
  {| left_family := λ a ↦ P (@pushl A B C f g a); right_family := λ a ↦ P (@pushr A B C f g a);
     overlap_equiv := λ a ↦ EquivalenceAlgebra.transport_equiv P (@pushout_eq_cocone A B C f g a) |}.

(** Keep the universe of the recursor family independent of the one used to
    apply the edge equivalence. Each factor can be instantiated separately. *)
Definition transport_pushout_eq_cocone {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : C) (v : left_family d (f a)) :
  transport (pushout_family d) (@pushout_eq_cocone A B C f g a) v = overlap_equiv d a v :=
  (transport_compose (λ T : Type ↦ T) (pushout_family d) (@pushout_eq_cocone A B C f g a) v ·
  ap (λ p ↦ transport (λ T : Type ↦ T) p v)
    (@Pushout_rec_beta_pushout_eq_cocone A B C f g Type (left_family d) (right_family d) (λ a ↦ ua (overlap_equiv d a)) a) ·
  UnivalentFamilies.transport_ua (overlap_equiv d a) v)%_eq.

Prod Inductive PushoutDescentSection {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) := {
  left_section : ∏ x, left_family d x;
  right_section : ∏ x, right_family d x;
  section_agreement : ∏ a : C, overlap_equiv d a (left_section (f a)) = right_section (g a)
}.
Include PushoutDescentSection.

Definition pushout_section {A B C : Type} {f : C → A} {g : C → B} {d : @PushoutDescent A B C f g} (s : @PushoutDescentSection A B C f g d) : ∏ z, pushout_family d z :=
  @Pushout_rect A B C f g (pushout_family d) (left_section s) (right_section s) (λ a ↦ (transport_pushout_eq_cocone d a _ · section_agreement s a)%_eq).

Definition pushout_section_eq_cocone {A B C : Type} {f : C → A} {g : C → B} {d : @PushoutDescent A B C f g} (s : @PushoutDescentSection A B C f g d) (a : C) :
  apd (pushout_section s) (@pushout_eq_cocone A B C f g a) = (transport_pushout_eq_cocone d a _ · section_agreement s a)%_eq :=
  @Pushout_rect_beta_pushout_eq_cocone A B C f g (pushout_family d) (left_section s) (right_section s) (λ a ↦ (transport_pushout_eq_cocone d a _ · section_agreement s a)%_eq) a.

Definition total_left {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : A) (x : left_family d a) : ∑ z, pushout_family d z := (@pushl A B C f g a,x).

Definition total_right {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : B) (x : right_family d a) : ∑ z, pushout_family d z := (@pushr A B C f g a,x).

Definition total_pushout_path {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : C) (x : left_family d (f a)) (y : right_family d (g a))
  (q : overlap_equiv d a x=y) : total_left d (f a) x=total_right d (g a) y :=
  Sig.path (P:=pushout_family d) (@pushout_eq_cocone A B C f g a) (transport_pushout_eq_cocone d a x · q)%_eq.
