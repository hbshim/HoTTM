(** * Mapping out of coequalizers and descent *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Coeq.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Foundation Require Import HigherInductives.
From HoTTM.Mathematics Require Import IdentityFamilies.
From HoTTM.Mathematics Require UnivalentFamilies.
From HoTTM.Infra Require Import Predicates.

Definition coequalizer_rect_prop {A B} {f g : A → B} (P : Coequalizer A B f g → Type)
  (h : ∏ z, ∏ x y : P z, x=y) (d : ∏ b, P (coeq b)) : ∏ z, P z :=
  Coequalizer_rect P d (λ a ↦ h _ _ _).

Definition coequalizer_rec_eta_homotopy {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :
  h ∼ Coequalizer_rec P (λ b ↦ h (coeq b)) (λ a ↦ ap h (coequalizer_eq_cocone a)).
Proof.
  unfold homotopy. refine '(Coequalizer_rect (λ z ↦ _ = _) (λ _ ↦ refl _) _). intro a. apply (eqv (lift_eq_between_maps_boundary _ _ _)).
  exact (Eq.unit _ · Coequalizer_rec_beta_coequalizer_eq_cocone P _ _ a · Eq.counit _)%_eq.
Defined.

Definition coequalizer_rec_eta {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :=
  funext_equiv _ _ (coequalizer_rec_eta_homotopy h).

Definition restrict_coequalizer_map {A B} {f g : A → B} {P} (h : Coequalizer A B f g → P) :
  ∑ k : B → P, ∏ a, k (f a) = k (g a) := (λ b ↦ h (coeq b), λ a ↦ ap h (coequalizer_eq_cocone a)).

Definition coequalizer_maps_equiv {A B} (f g : A → B) (P : Type) :
  (∑ k : B → P, ∏ a, k (f a)=k (g a)) ≃ (Coequalizer A B f g → P).
Proof.
  apply qinvmap_to_equiv. refine '{| qim_map := λ s ↦ Coequalizer_rec P s.1 s.2; qim_inv := restrict_coequalizer_map;
    qim_unit := _; qim_counit := λ h ↦ (coequalizer_rec_eta h)⁻¹%_eq |}.
  intros [k d]. apply (eqvInv (equiv_sig_eq _ _)). refine '(@Sig.pair _ _ (refl _) _).
  apply (eqv (funext_equiv _ _)). intro a. exact ((Coequalizer_rec_beta_coequalizer_eq_cocone P k d a)⁻¹%_eq).
Defined.

Definition coequalizer_map {A B A' B'} {f g : A → B} {f' g' : A' → B'} (h : A → A') (k : B → B')
  (p : k ∘ f ∼ f' ∘ h) (q : k ∘ g ∼ g' ∘ h) : Coequalizer A B f g → Coequalizer A' B' f' g' :=
  Coequalizer_rec _ (λ b ↦ coeq (k b)) (λ a ↦ (ap (@coeq A' B' f' g') (p a) ·
    coequalizer_eq_cocone (h a) · (ap (@coeq A' B' f' g') (q a))⁻¹)%_eq).

Definition coequalizer_map_eq_cocone {A B A' B'} {f g : A → B} {f' g' : A' → B'} (h : A → A') (k : B → B')
  (p : k ∘ f ∼ f' ∘ h) (q : k ∘ g ∼ g' ∘ h) (a : A) :
  ap (coequalizer_map h k p q) (coequalizer_eq_cocone a) =
  (ap (@coeq A' B' f' g') (p a) · coequalizer_eq_cocone (h a) · (ap (@coeq A' B' f' g') (q a))⁻¹)%_eq :=
  Coequalizer_rec_beta_coequalizer_eq_cocone _ _ _ a.

Prod Inductive CoequalizerDescent {A B : Type} {f g : A → B} := {
  object_family : B → Type;
  relation_equiv : ∏ a : A, object_family (f a) ≃ object_family (g a)
}.
Include CoequalizerDescent.

Definition coequalizer_family {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) : Coequalizer A B f g → Type :=
  @Coequalizer_rec A B f g Type (object_family d) (λ a ↦ ua (relation_equiv d a)).

Definition restrict_coequalizer_family {A B : Type} {f g : A → B} (P : Coequalizer A B f g → Type) : @CoequalizerDescent A B f g :=
  {| object_family := λ a ↦ P (@coeq A B f g a);
     relation_equiv := λ a ↦ EquivalenceAlgebra.transport_equiv P (@coequalizer_eq_cocone A B f g a) |}.

(** Keep the universe of the recursor family independent of the one used to
    apply the edge equivalence. Each factor can be instantiated separately. *)
Definition transport_coequalizer_eq_cocone {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : A) (v : object_family d (f a)) :
  transport (coequalizer_family d) (@coequalizer_eq_cocone A B f g a) v = relation_equiv d a v :=
  (transport_compose (λ T : Type ↦ T) (coequalizer_family d) (@coequalizer_eq_cocone A B f g a) v ·
  ap (λ p ↦ transport (λ T : Type ↦ T) p v)
    (@Coequalizer_rec_beta_coequalizer_eq_cocone A B f g Type (object_family d) (λ a ↦ ua (relation_equiv d a)) a) ·
  UnivalentFamilies.transport_ua (relation_equiv d a) v)%_eq.

Prod Inductive CoequalizerDescentSection {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) := {
  object_section : ∏ x, object_family d x;
  section_relation : ∏ a : A, relation_equiv d a (object_section (f a)) = object_section (g a)
}.
Include CoequalizerDescentSection.

Definition coequalizer_section {A B : Type} {f g : A → B} {d : @CoequalizerDescent A B f g} (s : @CoequalizerDescentSection A B f g d) : ∏ z, coequalizer_family d z :=
  @Coequalizer_rect A B f g (coequalizer_family d) (object_section s) (λ a ↦ (transport_coequalizer_eq_cocone d a _ · section_relation s a)%_eq).

Definition coequalizer_section_eq_cocone {A B : Type} {f g : A → B} {d : @CoequalizerDescent A B f g} (s : @CoequalizerDescentSection A B f g d) (a : A) :
  apd (coequalizer_section s) (@coequalizer_eq_cocone A B f g a) = (transport_coequalizer_eq_cocone d a _ · section_relation s a)%_eq :=
  @Coequalizer_rect_beta_coequalizer_eq_cocone A B f g (coequalizer_family d) (object_section s) (λ a ↦ (transport_coequalizer_eq_cocone d a _ · section_relation s a)%_eq) a.

Definition total_coequalizer_point {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : B) (x : object_family d a) : ∑ z, coequalizer_family d z := (@coeq A B f g a,x).

Definition total_coequalizer_path {A B : Type} {f g : A → B} (d : @CoequalizerDescent A B f g) (a : A) (x : object_family d (f a)) (y : object_family d (g a))
  (q : relation_equiv d a x=y) : total_coequalizer_point d (f a) x=total_coequalizer_point d (g a) y :=
  Sig.path (P:=coequalizer_family d) (@coequalizer_eq_cocone A B f g a) (transport_coequalizer_eq_cocone d a x · q)%_eq.
