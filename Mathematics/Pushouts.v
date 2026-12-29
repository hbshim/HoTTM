(** * Mapping out of pushouts and descent *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Pushout.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import IdentityFamilies.
From HoTTM.Mathematics Require UnivalentFamilies.

Definition push {A B C} {f : C → A} {g : C → B} (s : A + B) : Pushout A B C f g :=
  match s with Sum.inl a => Pushout.inl a | Sum.inr b => Pushout.inr b end.

Definition restrict_map {A B C P} {f : C → A} {g : C → B} (h : Pushout A B C f g → P) :
  ∑ d : (A → P) × (B → P), ∏ c, d.1 (f c)=d.2 (g c) :=
  ((λ a ↦ h (Pushout.inl a), λ b ↦ h (Pushout.inr b)),λ c ↦ ap h (Pushout.cocone c)).

Definition rec_eta {A B C P} {f : C → A} {g : C → B} (h : Pushout A B C f g → P) :
  Pushout.rec P (λ a ↦ h (Pushout.inl a)) (λ b ↦ h (Pushout.inr b)) (λ c ↦ ap h (Pushout.cocone c)) ∼ h.
Proof.
  unfold pointwise_equality. refine '(Pushout.rect (λ z ↦ _=_) (λ _ ↦ refl _) (λ _ ↦ refl _) _).
  intro c. apply (Equiv.map (lift_eq_between_maps_boundary _ _ _)).
  exact (Eq.unit _ · (Pushout.rec_beta_cocone P _ _ _ c)⁻¹ · Eq.counit _)%_eq.
Defined.

(** @math [1.3.40] Glue two maps with a chosen homotopy along the span. *)
Definition maps_equiv {A B C} (f : C → A) (g : C → B) (P : Type) :
  (∑ d : (A → P) × (B → P), ∏ c, d.1 (f c)=d.2 (g c)) ≃ (Pushout A B C f g → P).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ d ↦ Pushout.rec P d.1.1 d.1.2 d.2; inverse := restrict_map; unit := _;
    counit := λ h ↦ funext_equiv _ _ (rec_eta h) |}.
  intros [[k l] d]. apply (Equiv.inverse (sigma_eq_equiv _ _)). refine '(@Sig.pair _ _ (refl _) _).
  exact ((funext_equiv _ _ (Pushout.rec_beta_cocone P k l d))⁻¹%_eq).
Defined.

Definition swap {A B C} (f : C → A) (g : C → B) : Pushout A B C f g → Pushout B A C g f :=
  Pushout.rec _ Pushout.inr Pushout.inl (λ c ↦ (Pushout.cocone c)⁻¹%_eq).

Definition swap_involution {A B C} (f : C → A) (g : C → B) :
  swap g f ∘ swap f g ∼ id _.
Proof.
  unfold pointwise_equality. refine '(Pushout.rect (λ z ↦ _=_) (λ _ ↦ refl _) (λ _ ↦ refl _) _).
  intro c. apply (Equiv.map (lift_eq_between_maps_boundary (f:=swap g f ∘ swap f g)
    (g:=id (Pushout A B C f g)) _ _ _)). apply Eq.inv.
  exact ((Eq.counit _)⁻¹ · ap_compose (swap f g) (swap g f) _ ·
    ap (ap (swap g f)) (Pushout.rec_beta_cocone _ _ _ _ c) · ap_inv (swap g f) _ ·
    ap Eq.inv (Pushout.rec_beta_cocone _ _ _ _ c) · Eq.invol _ · (ap_id _)⁻¹ · (Eq.unit _)⁻¹)%_eq.
Defined.

Definition swap_equiv {A B C} (f : C → A) (g : C → B) : Pushout A B C f g ≃ Pushout B A C g f :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := swap f g; inverse := swap g f;
    unit := λ z ↦ (swap_involution f g z)⁻¹%_eq; counit := swap_involution g f |}.

Prod Inductive PushoutDescent {A B C : Type} {f : C → A} {g : C → B} :=
  left_family : A → Type;
  right_family : B → Type;
  overlap_equiv : ∏ a : C, left_family (f a) ≃ right_family (g a).
Export PushoutDescent (PushoutDescent(..), left_family_pred, right_family_pred).
Notation left_family := PushoutDescent.left_family (only parsing).
Notation right_family := PushoutDescent.right_family (only parsing).
Notation overlap_equiv := PushoutDescent.overlap_equiv (only parsing).

Definition family {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) : Pushout A B C f g → Type :=
  @Pushout.rec A B C f g Type (left_family d) (right_family d) (λ a ↦ ua (overlap_equiv d a)).

Definition restrict_family {A B C : Type} {f : C → A} {g : C → B} (P : Pushout A B C f g → Type) : @PushoutDescent A B C f g :=
  PushoutDescent.literal {| left_family := λ a ↦ P (@Pushout.inl A B C f g a); right_family := λ a ↦ P (@Pushout.inr A B C f g a);
     overlap_equiv := λ a ↦ EquivalenceAlgebra.transport_equiv P (@Pushout.cocone A B C f g a) |}.

(** Keep the universe of the recursor family independent of the one used to
    apply the edge equivalence. Each factor can be instantiated separately. *)
Definition transport_cocone {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : C) (v : left_family d (f a)) :
  transport (family d) (@Pushout.cocone A B C f g a) v = overlap_equiv d a v :=
  (transport_compose (λ T : Type ↦ T) (family d) (@Pushout.cocone A B C f g a) v ·
  ap (λ p ↦ transport (λ T : Type ↦ T) p v)
    (@Pushout.rec_beta_cocone A B C f g Type (left_family d) (right_family d) (λ a ↦ ua (overlap_equiv d a)) a) ·
  UnivalentFamilies.transport_ua (overlap_equiv d a) v)%_eq.

Prod Inductive PushoutDescentSection {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) :=
  left_section : ∏ x, left_family d x;
  right_section : ∏ x, right_family d x;
  section_agreement : ∏ a : C, overlap_equiv d a (left_section (f a)) = right_section (g a).
Export PushoutDescentSection (PushoutDescentSection(..), left_section_pred, right_section_pred).
Notation left_section := PushoutDescentSection.left_section (only parsing).
Notation right_section := PushoutDescentSection.right_section (only parsing).
Notation section_agreement := PushoutDescentSection.section_agreement (only parsing).

Definition section {A B C : Type} {f : C → A} {g : C → B} {d : @PushoutDescent A B C f g} (s : @PushoutDescentSection A B C f g d) : ∏ z, family d z :=
  @Pushout.rect A B C f g (family d) (left_section s) (right_section s) (λ a ↦ (transport_cocone d a _ · section_agreement s a)%_eq).

Definition section_cocone {A B C : Type} {f : C → A} {g : C → B} {d : @PushoutDescent A B C f g} (s : @PushoutDescentSection A B C f g d) (a : C) :
  apd (section s) (@Pushout.cocone A B C f g a) = (transport_cocone d a _ · section_agreement s a)%_eq :=
  @Pushout.rect_beta_cocone A B C f g (family d) (left_section s) (right_section s) (λ a ↦ (transport_cocone d a _ · section_agreement s a)%_eq) a.

Definition total_left {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : A) (x : left_family d a) : ∑ z, family d z := (@Pushout.inl A B C f g a,x).

Definition total_right {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : B) (x : right_family d a) : ∑ z, family d z := (@Pushout.inr A B C f g a,x).

Definition total_cocone {A B C : Type} {f : C → A} {g : C → B} (d : @PushoutDescent A B C f g) (a : C) (x : left_family d (f a)) (y : right_family d (g a))
  (q : overlap_equiv d a x=y) : total_left d (f a) x=total_right d (g a) y :=
  Sig.eq_of_lift (P:=family d) (@Pushout.cocone A B C f g a) (transport_cocone d a x · q)%_eq.
