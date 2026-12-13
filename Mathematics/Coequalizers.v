(** * Mapping out of coequalizers and descent *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Coeq.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import IdentityFamilies.
From HoTTM.Mathematics Require UnivalentFamilies.

Definition rect_prop {A B} {f g : A → B} (P : Coequalizer A B f g → Type)
  (h : ∏ z, ∏ x y : P z, x=y) (d : ∏ b, P (Coequalizer.incl b)) : ∏ z, P z :=
  Coequalizer.rect P d (λ a ↦ h _ _ _).

Definition rec_eta_homotopy {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :
  h ∼ Coequalizer.rec P (λ b ↦ h (Coequalizer.incl b)) (λ a ↦ ap h (Coequalizer.cocone a)).
Proof.
  unfold homotopy. refine '(Coequalizer.rect (λ z ↦ _ = _) (λ _ ↦ refl _) _). intro a. apply (Equiv.map (lift_eq_between_maps_boundary _ _ _)).
  exact (Eq.unit _ · Coequalizer.rec_beta_cocone P _ _ a · Eq.counit _)%_eq.
Defined.

Definition rec_eta {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :=
  funext_equiv _ _ (rec_eta_homotopy h).

Definition restrict_map {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :
  ∑ k : B → P, ∏ a, k (f a) = k (g a) := (λ b ↦ h (Coequalizer.incl b), λ a ↦ ap h (Coequalizer.cocone a)).

Definition maps_equiv {A B} (f g : A → B) (P : Type) :
  (∑ k : B → P, ∏ a, k (f a)=k (g a)) ≃ (Coequalizer A B f g → P).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ s ↦ Coequalizer.rec P s.1 s.2; QuasiInvertibleMap.inverse := restrict_map;
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := λ h ↦ (rec_eta h)⁻¹%_eq |}.
  intros [k d]. apply (Equiv.inverse (sigma_eq_equiv _ _)). refine '(@Sig.pair _ _ (refl _) _).
  rewrite <- (funext _ _). intro a. exact ((Coequalizer.rec_beta_cocone P k d a)⁻¹%_eq).
Defined.

Definition map {A B A' B'} {f g : A → B} {f' g' : A' → B'} (h : A → A') (k : B → B')
  (p : k ∘ f ∼ f' ∘ h) (q : k ∘ g ∼ g' ∘ h) : Coequalizer A B f g → Coequalizer A' B' f' g' :=
  Coequalizer.rec _ (λ b ↦ Coequalizer.incl (k b)) (λ a ↦ (ap (@Coequalizer.incl A' B' f' g') (p a) ·
    Coequalizer.cocone (h a) · (ap (@Coequalizer.incl A' B' f' g') (q a))⁻¹)%_eq).

Definition map_cocone {A B A' B'} {f g : A → B} {f' g' : A' → B'} (h : A → A') (k : B → B')
  (p : k ∘ f ∼ f' ∘ h) (q : k ∘ g ∼ g' ∘ h) (a : A) :
  ap (map h k p q) (Coequalizer.cocone a) =
  (ap (@Coequalizer.incl A' B' f' g') (p a) · Coequalizer.cocone (h a) · (ap (@Coequalizer.incl A' B' f' g') (q a))⁻¹)%_eq :=
  Coequalizer.rec_beta_cocone _ _ _ a.

Prod Inductive CoequalizerDescent {A B : Type} {f g : A → B} := {
  object_family : B → Type;
  relation_equiv : ∏ a : A, object_family (f a) ≃ object_family (g a)
}.
Export CoequalizerDescent (CoequalizerDescent(..), object_family_pred).
Notation object_family := CoequalizerDescent.object_family (only parsing).
Notation relation_equiv := CoequalizerDescent.relation_equiv (only parsing).

Definition family {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) : Coequalizer A B f g → Type :=
  @Coequalizer.rec A B f g Type (object_family d) (λ a ↦ ua (relation_equiv d a)).

Definition restrict_family {A B : Type} {f g : A → B} (P : Coequalizer A B f g → Type) : @CoequalizerDescent A B f g :=
  {| object_family := λ a ↦ P (@Coequalizer.incl A B f g a);
     relation_equiv := λ a ↦ EquivalenceAlgebra.transport_equiv P (@Coequalizer.cocone A B f g a) |}.

(** Keep the universe of the recursor family independent of the one used to
    apply the edge equivalence. Each factor can be instantiated separately. *)
Definition transport_cocone {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : A) (v : object_family d (f a)) :
  transport (family d) (@Coequalizer.cocone A B f g a) v = relation_equiv d a v :=
  (transport_compose (λ T : Type ↦ T) (family d) (@Coequalizer.cocone A B f g a) v ·
  ap (λ p ↦ transport (λ T : Type ↦ T) p v)
    (@Coequalizer.rec_beta_cocone A B f g Type (object_family d) (λ a ↦ ua (relation_equiv d a)) a) ·
  UnivalentFamilies.transport_ua (relation_equiv d a) v)%_eq.

Prod Inductive CoequalizerDescentSection {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) := {
  object_section : ∏ x, object_family d x;
  section_relation : ∏ a : A, relation_equiv d a (object_section (f a)) = object_section (g a)
}.
Export CoequalizerDescentSection (CoequalizerDescentSection(..), object_section_pred).
Notation object_section := CoequalizerDescentSection.object_section (only parsing).
Notation section_relation := CoequalizerDescentSection.section_relation (only parsing).

Definition section {A B : Type} {f g : A → B} {d : @CoequalizerDescent A B f g} (s : @CoequalizerDescentSection A B f g d) : ∏ z, family d z :=
  @Coequalizer.rect A B f g (family d) (object_section s) (λ a ↦ (transport_cocone d a _ · section_relation s a)%_eq).

Definition section_cocone {A B : Type} {f g : A → B} {d : @CoequalizerDescent A B f g} (s : @CoequalizerDescentSection A B f g d) (a : A) :
  apd (section s) (@Coequalizer.cocone A B f g a) = (transport_cocone d a _ · section_relation s a)%_eq :=
  @Coequalizer.rect_beta_cocone A B f g (family d) (object_section s) (λ a ↦ (transport_cocone d a _ · section_relation s a)%_eq) a.

Definition total_incl {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : B) (x : object_family d a) : ∑ z, family d z := (@Coequalizer.incl A B f g a,x).

Definition total_cocone {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : A) (x : object_family d (f a)) (y : object_family d (g a))
  (q : relation_equiv d a x=y) : total_incl d (f a) x=total_incl d (g a) y :=
  Sig.eq_of_lift (P:=family d) (@Coequalizer.cocone A B f g a) (transport_cocone d a x · q)%_eq.
