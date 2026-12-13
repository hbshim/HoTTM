(** * Homeomorphisms and embeddings *)
From HoTTM.Mathematics.Topology Require Export Subspaces.
From HoTTM.Mathematics Require Import SetsAndEmbeddings DependentSums MapRelations.
Local Open Scope subset_scope.

Definition equiv_image {X Y} (e : X ≃ Y) (A : Subset X) :
  direct_image e A = preimage (Equiv.inverse e) A.
Proof.
  apply subset_ext.
  - apply ((image_preimage e _ _).2). intros x a. exact (transport (λ z ↦ HProp.carrier (A z)) (Equiv.unit e x) a).
  - intros y a. exact (ptr {| Fiber.point := (Equiv.inverse e y,a); Fiber.eq := Equiv.counit e y |}).
Defined.

Definition inverse_continuous_iff_open {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  continuous S T (Equiv.inverse e) ↔ open_map T S e.
Proof.
  refine '(_, _).
  - intros c U u. change (HProp.carrier (is_open S (direct_image e U))). rewrite (equiv_image e U). exact (c U u).
  - intros o U u. change (HProp.carrier (is_open S (preimage (Equiv.inverse e) U))). rewrite <- (equiv_image e U). exact (o U u).
Defined.

Definition closed_of_inverse_continuous {X Y} {T : Topology X} {S : Topology Y} (e : X ≃ Y)
  (c : continuous S T (Equiv.inverse e)) : closed_map T S e :=
  λ V v ↦ transport (λ U ↦ HProp.carrier (closed S U)) (equiv_image e V)⁻¹%_eq (closed_preimages c V v).

Definition inverse_continuous_iff_closed {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  continuous S T (Equiv.inverse e) ↔ closed_map T S e.
Proof.
  refine '(_, _).
  - exact (closed_of_inverse_continuous e).
  - intro k. apply continuous_of_closed_preimages. intros V v.
    exact (transport (λ U ↦ HProp.carrier (closed S U)) (equiv_image e V) (k V v)).
Defined.

Definition equiv_subsets {X Y} (e : X ≃ Y) : Subset X ≃ Subset Y.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := direct_image e; QuasiInvertibleMap.inverse := preimage e;
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro A. apply subset_ext.
    + exact (image_intro e A).
    + intros x w. refine '(PropTrunc_rec (HProp.witness (A x)) _ w). intros [[z a] p].
      exact (transport (λ t ↦ HProp.carrier (A t)) (equiv_injective e p) a).
  - intro V. apply subset_ext.
    + exact ((image_preimage e _ V).2 (subset_refl _)).
    + intros y v. exact (ptr {| Fiber.point := (Equiv.inverse e y,transport (λ t ↦ HProp.carrier (V t)) (Equiv.counit e y)⁻¹%_eq v);
        Fiber.eq := Equiv.counit e y |}).
Defined.

Definition homeomorphism_iff_opens {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  (continuous T S e × continuous S T (Equiv.inverse e)) ↔
    (∏ U, is_open T U ↔ is_open S (direct_image e U)).
Proof.
  pose (E := equiv_subsets e). refine '(_, _).
  - intros [c back] U. refine '(((inverse_continuous_iff_open T S e).1 back U), _).
    intro o. exact (transport (λ V ↦ HProp.carrier (is_open T V)) (Equiv.unit E U)⁻¹%_eq (c _ o)).
  - intro h. refine '(_, _).
    + intros V v. apply ((h _).2). exact (transport (λ U ↦ HProp.carrier (is_open S U)) (Equiv.counit E V)⁻¹%_eq v).
    + exact ((inverse_continuous_iff_open T S e).2 (λ U ↦ (h U).1)).
Defined.

Definition homeomorphism_iff_closed {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  (continuous T S e × continuous S T (Equiv.inverse e)) ↔
    (∏ V, closed T V ↔ closed S (direct_image e V)).
Proof.
  pose (E := equiv_subsets e). refine '(_, _).
  - intros [c back] V. refine '(((inverse_continuous_iff_closed T S e).1 back V), _).
    intro v. exact (transport (λ U ↦ HProp.carrier (closed T U)) (Equiv.unit E V)⁻¹%_eq (closed_preimages c _ v)).
  - intro h. refine '(_, _).
    + apply continuous_of_closed_preimages. intros V v. apply ((h _).2).
      exact (transport (λ U ↦ HProp.carrier (closed S U)) (Equiv.counit E V)⁻¹%_eq v).
    + exact ((inverse_continuous_iff_closed T S e).2 (λ V ↦ (h V).1)).
Defined.

Definition homeomorphism_opens {X Y} {T : Topology X} {S : Topology Y} (H : Homeomorphism T S) :
  (∑ U, is_open T U) ≃ (∑ V, is_open S V) :=
  sigma_map_equiv (equiv_subsets (homeo_equiv H)) (λ U ↦ iff_hprop_eq_equiv _ _
    ((homeomorphism_iff_opens T S (homeo_equiv H)).1 (homeo_continuous H,homeo_inverse_continuous H) U)).

(** A homeomorphism identifies the types of open subsets. The witness on
    sets is direct image, with openness supplied by both continuity laws. *)
Definition homeomorphism_open_sets_identity {X Y} {T : Topology X} {S : Topology Y}
  (H : Homeomorphism T S) : (∑ U, is_open T U) = (∑ V, is_open S V) :=
  ua (homeomorphism_opens H).

Definition homeomorphism_closed_sets {X Y} {T : Topology X} {S : Topology Y}
  (H : Homeomorphism T S) : (∑ U, closed T U) ≃ (∑ V, closed S V).
Proof.
  pose (E := equiv_subsets (homeo_equiv H)). apply (sigma_map_equiv E).
  intro U. apply (iff_hprop_eq_equiv (closed T U) (closed S (E U))). refine '(_, _).
  - exact (closed_of_inverse_continuous (homeo_equiv H) (homeo_inverse_continuous H) U).
  - intro v. exact (transport (λ V ↦ HProp.carrier (closed T V)) (Equiv.unit E U)⁻¹%_eq
      (closed_preimages (homeo_continuous H) _ v)).
Defined.

Definition homeomorphism_iff_closure {X Y} {T : Topology X} {S : Topology Y}
  (I : Interiors T) (K : Interiors S) (e : X ≃ Y) :
  (continuous T S e × continuous S T (Equiv.inverse e)) ↔
  (∏ A, direct_image e (closure I A) = closure K (direct_image e A)).
Proof.
  refine '(_, _).
  - intros [c back] A. apply subset_ext.
    + exact (closure_image I K c A).
    + apply (closure_least K ((inverse_continuous_iff_closed T S e).1 back _ (closure_closed I A))).
      apply ((image_preimage e _ _).2). intros x a. exact (image_intro e _ x (closure_above I A x a)).
  - intro h. refine '(_, _).
    + exact (continuous_of_closure_image I K e (λ A ↦ mem_eq (h A))).
    + apply ((inverse_continuous_iff_closed T S e).2). intros V v. apply ((closure_fixed K _).2).
      exact ((h V)⁻¹ · ap (direct_image e) ((closure_fixed I V).1 v))%_eq.
Defined.

Section Image.
  Context {X Y : Type} (sy : is_set Y) (f : X → Y) (inj : injective f).
  Local Definition fiber_point (w : image f) : Fiber.Fiber f w.1 :=
    PropTrunc_rec (prop_of_eq_contr (injective_embedding_set f inj sy w.1)) (id _) w.2.
  Local Definition inverse (w : image f) := Fiber.point (fiber_point w).

  Definition equiv_onto_image : X ≃ image f.
  Proof.
    equiv_from_qinv. refine '{| QuasiInvertibleMap.map := corestrict_image f; QuasiInvertibleMap.inverse := inverse;
      QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intro x. exact ((inj _ x (Fiber.eq (fiber_point (corestrict_image f x))))⁻¹%_eq).
    - intro w. exact (Equiv.inverse (subtype_eq_equiv (λ y ↦ HProp.witness (image_pred f y))
        (corestrict_image f (inverse w)) w) (Fiber.eq (fiber_point w))).
  Defined.
End Image.

Definition embedding_onto_image {X Y} (sy : is_set Y) {T : Topology X} {S : Topology Y}
  {f : X → Y} (b : embedding T S f) : Homeomorphism T (subspace S (image_pred f)).
Proof.
  refine '{| homeo_equiv := equiv_onto_image sy f b.1; homeo_continuous := _; homeo_inverse_continuous := _ |}.
  - apply ((induced_universal T S Sig.pr1 (corestrict_image f)).2). exact b.2.2.
  - pose (R := subspace S (image_pred f)).
    assert (c : continuous R (induced_topology S f) (inverse sy f b.1)).
    { apply ((induced_universal R S f _).2).
      exact (continuous_homotopy (λ w ↦ (Fiber.eq (fiber_point sy f b.1 w))⁻¹%_eq)
        (induced_continuous S Sig.pr1)). }
    exact (continuous_compose c b.2.1).
Defined.

Definition embedding_from_image {X Y} {T : Topology X} {S : Topology Y} (f : X → Y)
  (H : Homeomorphism T (subspace S (image_pred f))) (h : homeo_equiv H ∼ corestrict_image f) :
  embedding T S f.
Proof.
  pose (e := homeo_equiv H). refine '(_, _).
  - intros x z p. apply (equiv_injective e).
    exact (h x · Equiv.inverse (subtype_eq_equiv (λ y ↦ HProp.witness (image_pred f y))
      (corestrict_image f x) (corestrict_image f z)) p · (h z)⁻¹)%_eq.
  - refine '(_, _).
    + pose (c := (induced_universal (induced_topology S f) S Sig.pr1 (corestrict_image f)).2
        (induced_continuous S f)).
      exact (continuous_homotopy (λ x ↦ ((Equiv.unit e x) · ap (Equiv.inverse e) (h x))⁻¹%_eq)
        (continuous_compose c (homeo_inverse_continuous H))).
    + exact (continuous_compose (continuous_homotopy h (homeo_continuous H)) (induced_continuous S Sig.pr1)).
Defined.

