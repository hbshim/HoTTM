(** * The interval, the circle and suspensions *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/HIT/Interval.v, theories/Spaces/Circle.v, theories/Homotopy/Suspension.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import IdentityFamilies.

(** ** The interval *)

(** @math [1.3.10] The segment contracts the interval. *)
Definition interval_contraction : is_contractible Interval :=
  (i0, Interval_rect (λ z ↦ i0 = z) (refl i0) seg
    (Equiv.map (lift_eq_right_equiv seg (refl i0) seg) (Eq.unit seg))).

(** ** The circle *)

Definition circle_map_of_loop (P : Type) (s : ∑ b : P, b=b) : Circle → P := Circle_rec P s.1 s.2.

(** @math [1.3.20] A map out of the circle amounts to a point with a loop. *)
Definition circle_maps_equiv (P : Type) : (∑ b : P, b=b) ≃ (Circle → P).
Proof.
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := circle_map_of_loop P;
    inverse := λ g ↦ @Sig.pair P (λ b ↦ b=b) (g Circle.base) (ap g Circle.loop); unit := _; counit := _ |}.
  - intros [b l]. exact (ap (@Sig.pair P (λ x ↦ x=x) b) (Circle_rec_beta_loop P b l)⁻¹%_eq).
  - intro g. refine '(funext_equiv _ _ _). refine '(Circle_rect (λ z ↦ Circle_rec P (g Circle.base) (ap g Circle.loop) z = g z) (refl _) _).
    apply (Equiv.map (lift_eq_between_maps_boundary _ _ _)).
    exact (Eq.unit _ · (Circle_rec_beta_loop P (g Circle.base) (ap g Circle.loop))⁻¹ · Eq.counit _)%_eq.
Defined.

(** ** Suspensions *)

Definition suspension_pt_eq_rect {A B} (f g : Suspension A → B) (n : f north=g north) (s : f south=g south)
  (h : ∏ a, (ap f (merid a) · s)%_eq = (n · ap g (merid a))%_eq) : f ∼ g :=
  Suspension_rect (λ z ↦ f z=g z) n s (λ a ↦ Equiv.map (lift_eq_between_maps_boundary (merid a) n s) (h a)⁻¹%_eq).

Definition suspension_rec_pt_eq {A B} {n s n' s' : B} (d : A → n=s) (k : A → n'=s')
  (p : n=n') (q : s=s') (h : ∏ a, (d a · q)%_eq = (p · k a)%_eq) :
  Suspension_rec B n s d ∼ Suspension_rec B n' s' k :=
  suspension_pt_eq_rect (Suspension_rec B n s d) (Suspension_rec B n' s' k) p q (λ a ↦ (rwhisker (Suspension_rec_beta_merid B n s d a) q ·
    h a · lwhisker p (Suspension_rec_beta_merid B n' s' k a)⁻¹%_eq)%_eq).

Definition suspension_rec_eta_pt_eq {A B} (f : Suspension A → B) :
  f ∼ Suspension_rec B (f north) (f south) (λ a ↦ ap f (merid a)) :=
  suspension_pt_eq_rect f (Suspension_rec B (f north) (f south) (λ a ↦ ap f (merid a))) (refl _) (refl _) (λ a ↦ ((Eq.counit _)⁻¹ ·
    (Suspension_rec_beta_merid B _ _ _ a)⁻¹ · (Eq.unit _)⁻¹)%_eq).

Definition suspension_rec_eta {A B} (f : Suspension A → B) := funext_equiv _ _ (suspension_rec_eta_pt_eq f).

Definition suspension_map {A B} (f : A → B) : Suspension A → Suspension B :=
  Suspension_rec _ north south (λ a ↦ merid (f a)).

Definition suspension_map_merid {A B} (f : A → B) (a : A) :
  ap (suspension_map f) (merid a)=merid (f a) := Suspension_rec_beta_merid _ _ _ _ a.

Definition suspension_map_compose {A B C} (f : A → B) (g : B → C) :
  suspension_map (g ∘ f) ∼ suspension_map g ∘ suspension_map f :=
  suspension_pt_eq_rect (suspension_map (g ∘ f)) (suspension_map g ∘ suspension_map f) (refl _) (refl _) (λ a ↦ ((Eq.counit _)⁻¹ · suspension_map_merid _ a ·
    (suspension_map_merid g (f a))⁻¹ · ap (ap (suspension_map g)) (suspension_map_merid f a)⁻¹%_eq ·
    (ap_compose (suspension_map f) (suspension_map g) (@merid A a))⁻¹ · (Eq.unit _)⁻¹)%_eq).

Definition suspension_map_id {A} : suspension_map (id A) ∼ id (Suspension A) :=
  suspension_pt_eq_rect (suspension_map (id A)) (id (Suspension A)) (refl _) (refl _) (λ a ↦ ((Eq.counit _)⁻¹ · suspension_map_merid _ a · (ap_id _)⁻¹ · (Eq.unit _)⁻¹)%_eq).

Definition suspension_map_pt_eq {A B} {f g : A → B} (h : f ∼ g) : suspension_map f ∼ suspension_map g :=
  suspension_rec_pt_eq _ _ (refl _) (refl _) (λ a ↦ ((Eq.counit _)⁻¹ · ap (@merid B) (h a) · (Eq.unit _)⁻¹)%_eq).

(** @math [1.3.30] Two poles and a path between their images for each point of the equator. *)
Definition suspension_maps_equiv (A B : Type) : (Suspension A → B) ≃ (∑ s : B × B, A → s.1=s.2).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ f : Suspension A → B ↦ @Sig.pair (B × B) (λ s ↦ A → s.1=s.2)
    (f north,f south) (λ a ↦ ap f (merid a));
    inverse := λ s ↦ Suspension_rec B s.1.1 s.1.2 s.2; unit := suspension_rec_eta; counit := _ |}.
  intros [[n s] d]. apply (Equiv.inverse (sigma_eq_equiv _ _)). refine '(@Sig.pair _ _ (refl _) _).
  exact (funext_equiv _ _ (Suspension_rec_beta_merid B n s d)).
Defined.

Definition suspension_reflect (A : Type) : Suspension A → Suspension A := Suspension_rec _ south north (λ a ↦ (merid a)⁻¹%_eq).

Definition suspension_reflect_involution (A : Type) : suspension_reflect A ∘ suspension_reflect A ∼ id _.
Proof.
  refine '(suspension_pt_eq_rect (suspension_reflect A ∘ suspension_reflect A) (id (Suspension A)) (refl _) (refl _) _). intro a.
  exact ((Eq.counit _)⁻¹ · ap_compose (suspension_reflect A) (suspension_reflect A) (@merid A a) ·
    ap (ap (suspension_reflect A)) (Suspension_rec_beta_merid _ _ _ _ a) · ap_inv (suspension_reflect A) (@merid A a) ·
    ap Eq.inv (Suspension_rec_beta_merid _ _ _ _ a) · Eq.invol _ · (ap_id _)⁻¹ · (Eq.unit _)⁻¹)%_eq.
Defined.

Definition suspension_reflection_equiv (A : Type) : Suspension A ≃ Suspension A :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := suspension_reflect A; inverse := suspension_reflect A;
    unit := λ z ↦ (suspension_reflect_involution A z)⁻¹%_eq; counit := suspension_reflect_involution A |}.
