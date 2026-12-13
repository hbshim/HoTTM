(** * Identity families and changes of endpoints *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Paths.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export EquivalenceAlgebra.

Definition transport_loop {A : Type} {x1 x2 : A} (p : x1 = x2) (q : x1 = x1)
  : transport (λ x ↦ x = x) p q = (p⁻¹ · q · p)%_eq.
Proof.
  revert q.
  elim p using eq_rect.
  clear x1 x2 p.
  intros x q.
  exact ((Eq.unit q)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition transport_eq_from_map {A B : Type} {f : A → B} {x1 x2 : A} {y : B}
  (p : x1 = x2) (q : f x1 = y)
  : transport (λ x ↦ f x = y) p q = ((ap f p)⁻¹ · q)%_eq.
Proof.
  revert q. elim p using eq_rect. clear x1 x2 p. intros x q. exact ((Eq.unit q)⁻¹%_eq).
Defined.

Definition transport_eq_to_map {A B : Type} {g : A → B} {y1 y2 : A} {x : B}
  (p : y1 = y2) (q : x = g y1)
  : transport (λ y ↦ x = g y) p q = (q · (ap g p))%_eq.
Proof.
  revert q. elim p using eq_rect. clear y1 y2 p. intros x0 q. exact (Eq.counit q).
Defined.

Definition transport_eq_between_maps {A B : Type} {f g : A → B} {x1 x2 : A}
  (p : x1 = x2) (q : f x1 = g x1)
  : transport (λ x ↦ f x = g x) p q = ((ap f p)⁻¹ · q · (ap g p))%_eq.
Proof.
  revert q.
  elim p using eq_rect.
  clear x1 x2 p.
  intros x q.
  exact ((Eq.unit q)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition transport_eq_between_sections {A : Type} {B : A → Type}
  {f g : forall a, B a} {x1 x2 : A} (p : x1 = x2) (q : f x1 = g x1)
: transport (λ x ↦ f x = g x) p q
  = ((apd f p)⁻¹ · ap (transport B p) q · (apd g p))%_eq.
Proof.
  revert q.
  elim p using eq_rect.
  clear x1 x2 p.
  intros x q.
  exact ((ap_id q)⁻¹ · (Eq.unit _)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition solve_composite_boundary {A} {w x y z : A} (p : x=w) (q : x=y) (r : y=z) (s : w=z)
  (h : (p · s)%_eq = (q · r)%_eq) : ((p⁻¹ · q) · r)%_eq = s :=
  ((Eq.assoc _ _ _)⁻¹ · lwhisker (p⁻¹%_eq) h⁻¹%_eq · (Eq.assoc p⁻¹%_eq p s · ap (λ t ↦ (t · s)%_eq) (Eq.linv p) · Eq.unit s)%_eq)%_eq.

Definition transport_binary_eq {A B C} {f : A → C} {g : B → C} {a a' b b'}
  (p : a=a') (q : b=b') (r : f a=g b) :
  transport_binary (λ x y ↦ f x=g y) p q r = (((ap f p)⁻¹ · r) · ap g q)%_eq.
Proof.
  revert q r.
  elim p using eq_rect.
  clear a a' p.
  intros x q r.
  revert r.
  elim q using eq_rect.
  clear b b' q.
  intros x0 r.
  exact ((Eq.unit r)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition concat_left_equiv {A} {x y : A} (p : x=y) (z : A) : (y=z) ≃ (x=z) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := Eq.concat p; QuasiInvertibleMap.inverse := Eq.concat (p⁻¹%_eq);
    QuasiInvertibleMap.unit := λ q ↦ ((Eq.assoc p⁻¹%_eq p q · ap (λ t ↦ (t · q)%_eq) (Eq.linv p) · Eq.unit q)%_eq)⁻¹%_eq; QuasiInvertibleMap.counit := cancel_inverse_left p |}.

Definition concat_right_equiv {A} {y z : A} (p : y=z) (x : A) : (x=y) ≃ (x=z) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := λ q ↦ (q · p)%_eq; QuasiInvertibleMap.inverse := λ q ↦ (q · p⁻¹)%_eq;
    QuasiInvertibleMap.unit := λ q ↦ (cancel_inverse_right q p)⁻¹%_eq; QuasiInvertibleMap.counit := λ q ↦ cancel_inverse_then_right q p |}.

Definition lwhisker_equiv {A} {x y z : A} (p : x=y) (q r : y=z) : (q=r) ≃ ((p · q)%_eq=(p · r)%_eq) := equiv_ap_equiv (concat_left_equiv p z) q r.

Definition rwhisker_equiv {A} {x y z : A} (p q : x=y) (r : y=z) : (p=q) ≃ ((p · r)%_eq=(q · r)%_eq) := equiv_ap_equiv (concat_right_equiv r x) p q.

Definition equiv_map_eq {A B} (e : A ≃ B) (x : A) (y : B) : (x=Equiv.inverse e y) ≃ (e x=y) :=
  equiv_compose (equiv_ap_equiv e _ _) (concat_right_equiv (Equiv.counit e y) _).

Definition inverse_map_eq {A B} (e : A ≃ B) (x : B) (y : A) : (x=e y) ≃ (Equiv.inverse e x=y) :=
  equiv_compose (equiv_ap_equiv (equiv_inverse e) _ _) (concat_right_equiv (Equiv.unit e y)⁻¹%_eq _).

Definition eq_equiv_map {A B} (e : A ≃ B) (x : A) (y : B) : (Equiv.inverse e y=x) ≃ (y=e x) :=
  equiv_compose (equiv_ap_equiv e _ _) (concat_left_equiv (Equiv.counit e y)⁻¹%_eq _).

Definition eq_inverse_map {A B} (e : A ≃ B) (x : B) (y : A) : (e y=x) ≃ (y=Equiv.inverse e x) :=
  equiv_compose (equiv_ap_equiv (equiv_inverse e) _ _) (concat_left_equiv (Equiv.unit e y) _).

Definition lift_eq_source_boundary {A : Type} {x1 x2 y : A}
  (p : x1 = x2) (q : x1 = y) (r : x2 = y)
  : (q = (p · r)%_eq) ≃ Sig.lift (λ x ↦ x = y) p q r.
Proof.
  revert q r. elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv (refl q) (Eq.unit r)).
Defined.

Definition lift_loop_boundary {A : Type} {x1 x2 : A}
  (p : x1 = x2) (q : x1 = x1) (r : x2 = x2)
  : ((q · p)%_eq = (p · r)%_eq) ≃ Sig.lift (λ x ↦ x = x) p q r.
Proof.
  revert q r. elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit q)⁻¹%_eq) (Eq.unit r)).
Defined.

Definition lift_eq_from_map_boundary {A B : Type} {f : A → B} {x1 x2 : A} {y : B}
  (p : x1 = x2) (q : f x1 = y) (r : f x2 = y)
  : (q = (ap f p · r)%_eq) ≃ Sig.lift (λ x ↦ f x = y) p q r.
Proof.
  revert q r. elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv (refl q) (Eq.unit r)).
Defined.

Definition lift_eq_between_maps_boundary {A B : Type} {f g : A → B} {x1 x2 : A}
  (p : x1 = x2) (q : f x1 = g x1) (r : f x2 = g x2)
  : ((q · ap g p)%_eq = (ap f p · r)%_eq) ≃ Sig.lift (λ x ↦ f x = g x) p q r.
Proof.
  exact (equiv_compose (eq_inversion_equiv _ _)
    (equiv_compose EqualitySquare.EqualitySquare.of_boundary
      (equiv_inverse (EqualitySquare.EqualitySquare.of_lift (f:=f) (g:=g) (p:=p) (q:=q) (q0:=r))))).
Defined.

Definition lift_eq_composite_id_boundary {A B : Type} {f : A → B} {g : B → A}
  {x1 x2 : A} (p : x1 = x2) (q : g (f x1) = x1) (r : g (f x2) = x2)
  : ((q · p)%_eq = (ap g (ap f p) · r)%_eq)
  ≃
  (transport (λ x ↦ g (f x) = x) p q = r).
Proof.
  revert q r. elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit q)⁻¹%_eq) (Eq.unit r)).
Defined.

Definition lift_eq_id_composite_boundary {A B : Type} {f : A → B} {g : B → A}
  {x1 x2 : A} (p : x1 = x2) (q : x1 = g (f x1)) (r : x2 = g (f x2))
  : ((q · ap g (ap f p))%_eq = (p · r)%_eq)
  ≃
  (transport (λ x ↦ x = g (f x)) p q = r).
Proof.
  revert q r. elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit q)⁻¹%_eq) (Eq.unit r)).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
(* The two extensions use independent function universes k and s with one
   univalence witness ceiling h. This preserves the open counit at k < s. *)
Definition eq_dom_rect_equiv@{i j s k h | i <= k, j <= k, k <= s, s < h}
  {A : Type@{i}} (a : A) (P : ∏ x, (a=x) → Type@{j}) :
  Equiv@{j s s} (P a (refl a)) (∏ x p, P x p).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := eq_dom_rect a P; QuasiInvertibleMap.inverse := λ f ↦ f a (refl a);
  QuasiInvertibleMap.unit := λ _ ↦ refl _; QuasiInvertibleMap.counit := _ |}.
  intro f.
  refine '(funext_equiv@{i k s h} _ _ _). intro x.
  refine '(funext_equiv@{i j k h} _ _ _). intro p.
  revert a x p P f. intros lhs rhs [x] P f. clear lhs rhs.
  exact (refl _).
Defined.

Definition eq_cod_rect_equiv@{i j s k h d | i <= k, j <= k, k <= s, s < h, j < d, i <= d}
  {A : Type@{i}} (a : A) (P : ∏ x, (x=a) → Type@{j}) :
  Equiv@{j s s} (P a (refl a)) (∏ x p, P x p).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := eq_cod_based_rect a P; QuasiInvertibleMap.inverse := λ f ↦ f a (refl a);
  QuasiInvertibleMap.unit := λ _ ↦ refl _; QuasiInvertibleMap.counit := _ |}.
  intro f.
  refine '(funext_equiv@{i k s h} _ _ _). intro x.
  refine '(funext_equiv@{i j k h} _ _ _). intro p.
  revert P f.
  elim p using eq_rect@{i d}.
  clear x a p.
  intros x P f.
  exact (refl _).
Defined.
