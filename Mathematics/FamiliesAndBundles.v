(** * Families, bundles and the object classifier *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/ObjectClassifier.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export UnivalentFamilies.

Prod Inductive PointedType := { pointed_carrier : Type; point : pointed_carrier }.
Export PointedType (PointedType(..), pointed_carrier_pred).
Notation pointed_carrier := PointedType.pointed_carrier (only parsing).
Notation point := PointedType.point (only parsing).

Definition family_sections_equiv {B : Type} (Q : Type → Type) :
  (B → ∑ X : Type, Q X) ≃ (∑ P : B → Type, ∏ b, Q (P b)).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ f : B → ∑ X : Type, Q X ↦
               @Sig.pair (B → Type) (λ P ↦ ∏ b, Q (P b)) (λ b ↦ (f b).1) (λ b ↦ (f b).2);
             QuasiInvertibleMap.inv := λ s : ∑ P : B → Type, ∏ b, Q (P b) ↦
               λ b ↦ @Sig.pair Type Q (s.1 b) (s.2 b);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro f. refine '(funext_equiv _ _ _). intro b.
    (* The carrier of this pair is itself a type. Its primitive eta case
       allows the total-family and classifier universes to remain independent. *)
    change (f b = @Sig.pair Type Q (f b).1 (f b).2).
    generalize (f b). intros [T q]. exact (refl _).
  - intros [P h]. exact (refl _).
Defined.

Prod Inductive Bundle@{i |} (B : Type@{i}) := {
  bundle_total : Type@{i};
  bundle_map : bundle_total → B
}.
Export Bundle (Bundle(..), bundle_total_pred).
Notation bundle_total := Bundle.bundle_total (only parsing).
Notation bundle_map := Bundle.bundle_map (only parsing).
Arguments bundle_total {B} _.
Arguments bundle_map {B} _.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition bundle_path {B : Type} {X Y : Type} (f : X → B) (g : Y → B) (p : X = Y)
  (q : transport (λ T : Type ↦ T → B) p f = g) :
  Build_Bundle B X f = Build_Bundle B Y g.
Proof.
  revert X Y p f g q. intros lhs rhs [x]. clear lhs rhs.
  intros f g q.
  exact (ap (Build_Bundle B _ ) q).
Defined.

Prod Inductive PointedBundle@{i |} (B : Type@{i}) (b : B) := {
  pointed_total : Type@{i};
  pointed_map : pointed_total → B;
  total_point : pointed_total;
  point_over : pointed_map total_point = b
}.
Export PointedBundle (PointedBundle(..), pointed_total_pred, pointed_map_pred, total_point_pred).
Notation pointed_total := PointedBundle.pointed_total (only parsing).
Notation pointed_map := PointedBundle.pointed_map (only parsing).
Notation total_point := PointedBundle.total_point (only parsing).
Notation point_over := PointedBundle.point_over (only parsing).
Arguments pointed_total {B b} _.
Arguments pointed_map {B b} _.
Arguments total_point {B b} _.
Arguments point_over {B b} _.

Definition forget_bundle_point {B : Type} {b : B} (r : PointedBundle B b) : Bundle B :=
  Build_Bundle B (pointed_total r) (pointed_map r).

Definition family_bundle@{i |} {B : Type@{i}} (P : B → Type@{i}) : Bundle@{i} B :=
  {| bundle_total := ∑ b : B, P b; bundle_map := @Sig.pr1 B P |}.

Definition bundle_family@{i |} {B : Type@{i}} (s : Bundle@{i} B) (b : B) : Type@{i} :=
  Fiber.Fiber (bundle_map s) b.

Definition bundle_fiber_point {B : Type} {b : B} (r : PointedBundle B b) :
  bundle_family (forget_bundle_point r) b :=
  {| Fiber.pt := total_point r; Fiber.eq := point_over r |}.

Definition family_bundle_equiv@{i +} (B : Type@{i}) : (B → Type@{i}) ≃ Bundle@{i} B.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := @family_bundle B; QuasiInvertibleMap.inv := @bundle_family B;
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro P. refine '(funext_equiv _ _ _). intro b. exact (ua (equiv_inverse (fiber_projection P b))).
  - intros [X f]. pose (e := total_fibers f).
    apply (bundle_path _ _ (ua e)).
    exact (transport_arrow_ua e (@Sig.pr1 B (Fiber.Fiber f))).
Defined.

Definition classifier_square {A : Type} (P : A → Type) :
  (∑ a : A, P a) ≃ (∑ a : A, ∑ T : PointedType, P a = pointed_carrier T).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ z : ∑ a : A, P a ↦
    @Sig.pair A (λ a ↦ ∑ T : PointedType, P a = pointed_carrier T) z.1
      (@Sig.pair PointedType (λ T ↦ P z.1 = pointed_carrier T)
        (Build_PointedType (P z.1) z.2) (refl _));
    QuasiInvertibleMap.inv := λ w : ∑ a : A, ∑ T : PointedType, P a = pointed_carrier T ↦
      @Sig.pair A P w.1 (transport (λ T : Type ↦ T) w.2.2⁻¹%_eq (point w.2.1));
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [a u]. exact (refl _).
  - intros [a [[T t] p]]. cbn in p.
    revert t. pattern T, p.
    apply (eq_dom_rect (P a)).
    intro t.
    exact (refl _).
Defined.

Definition classifying_marked_fiber {B : Type} (b : B) (F : Type) :
  (∑ P : B → Type, P b = F) ≃ (∑ s : Bundle B, bundle_family s b ≃ F).
Proof.
  pose (e := family_bundle_equiv B).
  refine '(equiv_compose _ (sigma_reindex e (λ s ↦ bundle_family s b ≃ F))).
  apply sigma_fiber_equiv. intro P.
  apply (equiv_compose (univalence_equiv (P b) F)).
  exact (idtoequiv (ap (λ R : B → Type ↦ R b ≃ F) (eqvUnit e P))).
Defined.

Definition mark_fiber_equiv {B F : Type} (b : B) (z : F) :
  (∑ s : Bundle B, bundle_family s b ≃ F) ≃
  (∑ t : PointedBundle B b, ∑ e : bundle_family (forget_bundle_point t) b ≃ F,
     z = e (bundle_fiber_point t)).
Proof.
  pose (S := ∑ s : Bundle B, bundle_family s b ≃ F).
  pose (C := λ s : S ↦ Equivalence.contractible_equiv_fiber s.2 z).
  refine '(equiv_compose (equiv_inverse (@equiv_sigma_contractible S
    (λ s ↦ {| contr := ∑ w : bundle_family s.1 b, z = s.2 w;
              contr_base := (C s).1; iscontr := (C s).2 |}))) _).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := _; QuasiInvertibleMap.inv := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [[[X f] e] [[x p] h]].
    exact (@Sig.pair _ (λ t : PointedBundle B b ↦ ∑ d : bundle_family (forget_bundle_point t) b ≃ F,
      z = d (bundle_fiber_point t)) (Build_PointedBundle B b X f x p) (e, h)).
  - intros [[X f x p] [e h]]. exact (((Build_Bundle B X f, e) : S), (@Fiber.Build_Fiber X B f b x p, h)).
  - intros [[[X f] e] [[x p] h]]. exact (refl _).
  - intros [[X f x p] [e h]]. exact (refl _).
Defined.

Definition classifying_fiber_property {B : Type} (Q : Type → Type) :
  (B → ∑ X : Type, Q X) ≃ (∑ s : Bundle B, ∏ b, Q (bundle_family s b)).
Proof.
  pose (e := family_bundle_equiv B).
  apply (equiv_compose (family_sections_equiv Q)).
  refine '(equiv_compose _ (sigma_reindex e (λ s ↦ ∏ b, Q (bundle_family s b)))).
  apply sigma_fiber_equiv. intro P.
  exact (idtoequiv (ap (λ R : B → Type ↦ ∏ b, Q (R b)) (eqvUnit e P))).
Defined.

Definition marked_fiber_property {B : Type} (Q : Type → Type)
  (prop : ∏ T : Type, ∏ u v : Q T, u = v) (b : B) (F : Type) (z : Q F) :
  (∑ P : B → ∑ X : Type, Q X, P b = @Sig.pair Type Q F z) ≃
  (∑ s : ∑ t : Bundle B, ∏ y, Q (bundle_family t y), bundle_family s.1 b ≃ F).
Proof.
  pose (e := classifying_fiber_property (B := B) Q).
  refine '(equiv_compose _ (sigma_reindex e (λ s ↦ bundle_family s.1 b ≃ F))).
  apply sigma_fiber_equiv. intro P.
  refine '(equiv_compose (sigma_subtype_paths prop (P b) (F, z)) _).
  refine '(equiv_compose (univalence_equiv (P b).1 F) _).
  pose (k := eqvUnit (family_bundle_equiv B) (λ y ↦ (P y).1)).
  exact (idtoequiv (ap (λ R : B → Type ↦ R b ≃ F) k)).
Defined.

Definition point_preserves_fiber_property {B F : Type} (b : B) (z : F) (Q : Type → Type) :
  (∑ s : ∑ t : Bundle B, ∏ y, Q (bundle_family t y), bundle_family s.1 b ≃ F) ≃
  (∑ t : ∑ p : PointedBundle B b, ∏ y, Q (bundle_family (forget_bundle_point p) y),
    ∑ e : bundle_family (forget_bundle_point t.1) b ≃ F, z = e (bundle_fiber_point t.1)).
Proof.
  pose (S := ∑ t : Bundle B, bundle_family t b ≃ F).
  pose (T := ∑ p : PointedBundle B b, ∑ e : bundle_family (forget_bundle_point p) b ≃ F,
    z = e (bundle_fiber_point p)).
  pose (D := λ s : S ↦ ∏ y, Q (bundle_family s.1 y)).
  pose (e := equiv_inverse (mark_fiber_equiv b z)).
  refine '(equiv_compose _ (equiv_compose (equiv_inverse (sigma_reindex e D)) _)).
  - equiv_from_qinv. refine '{| QuasiInvertibleMap.map := _; QuasiInvertibleMap.inv := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    + intros [[s q] d]. exact (((s,d) : S), q).
    + intros [[s d] q]. exact ((s,q), d).
    + intros [[s q] d]. exact (refl _).
    + intros [[s d] q]. exact (refl _).
  - equiv_from_qinv. refine '{| QuasiInvertibleMap.map := _; QuasiInvertibleMap.inv := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    + intros [[[X f x p] [d h]] q]. exact ((Build_PointedBundle B b X f x p,q), (d,h)).
    + intros [[[X f x p] q] [d h]]. exact (((Build_PointedBundle B b X f x p, (d,h)) : T), q).
    + intros [[[X f x p] [d h]] q]. exact (refl _).
    + intros [[[X f x p] q] [d h]]. exact (refl _).
Defined.
