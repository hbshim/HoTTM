(** * Homeomorphisms and embeddings (Willard §§7.8–7.9) *)
From HoTTM.Mathematics.Topology Require Export Subspaces.
From HoTTM.Mathematics Require Import SetsAndEmbeddings DependentSums MapRelations.
Local Set Universe Minimization ToSet.
Local Open Scope subset_scope.

Definition equiv_image {X Y} (e : X ≃ Y) (A : Subset X) :
  direct_image e A = preimage (eqvInv e) A.
Proof.
  apply subset_ext.
  - apply ((image_preimage e _ _).2). intros x a. exact (transport (λ z ↦ hprop (A z)) (eqvUnit e x) a).
  - intros y a. exact (ptr {| Fiber.pt := (eqvInv e y,a); Fiber.eq := eqvCounit e y |}).
Defined.

Definition inverse_continuous_iff_open {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  continuous S T (eqvInv e) ↔ open_map T S e.
Proof.
  refine '(_, _).
  - intros c U u. exact (transport (λ V ↦ hprop (is_open S V)) (equiv_image e U)⁻¹%_eq (c U u)).
  - intros o U u. exact (transport (λ V ↦ hprop (is_open S V)) (equiv_image e U) (o U u)).
Defined.

Definition closed_of_inverse_continuous {X Y} {T : Topology X} {S : Topology Y} (e : X ≃ Y)
  (c : continuous S T (eqvInv e)) : closed_map T S e :=
  λ V v ↦ transport (λ U ↦ hprop (closed S U)) (equiv_image e V)⁻¹%_eq (closed_preimages c V v).

Definition inverse_continuous_iff_closed {X Y} (d : DNE) (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  continuous S T (eqvInv e) ↔ closed_map T S e.
Proof.
  refine '(_, _).
  - exact (closed_of_inverse_continuous e).
  - intro k. apply (continuous_of_closed_preimages d). intros V v.
    exact (transport (λ U ↦ hprop (closed S U)) (equiv_image e V) (k V v)).
Defined.

Definition equiv_subsets {X Y} (e : X ≃ Y) : Subset X ≃ Subset Y.
Proof.
  apply qinvmap_to_equiv. refine '{| qim_map := direct_image e; qim_inv := preimage e;
    qim_unit := _; qim_counit := _ |}.
  - intro A. apply subset_ext.
    + exact (image_intro e A).
    + intros x w. refine '(PropTrunc_rec (isprop (A x)) _ w). intros [[z a] p].
      exact (transport (λ t ↦ hprop (A t)) (equiv_injective e p) a).
  - intro V. apply subset_ext.
    + exact ((image_preimage e _ V).2 (subset_refl _)).
    + intros y v. exact (ptr {| Fiber.pt := (eqvInv e y,transport (λ t ↦ hprop (V t)) (eqvCounit e y)⁻¹%_eq v);
        Fiber.eq := eqvCounit e y |}).
Defined.

Definition homeomorphism_iff_opens {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  (continuous T S e × continuous S T (eqvInv e)) ↔
    (∏ U, is_open T U ↔ is_open S (direct_image e U)).
Proof.
  pose (E := equiv_subsets e). refine '(_, _).
  - intros [c back] U. refine '(((inverse_continuous_iff_open T S e).1 back U), _).
    intro o. exact (transport (λ V ↦ hprop (is_open T V)) (eqvUnit E U)⁻¹%_eq (c _ o)).
  - intro h. refine '(_, _).
    + intros V v. apply ((h _).2). exact (transport (λ U ↦ hprop (is_open S U)) (eqvCounit E V)⁻¹%_eq v).
    + exact ((inverse_continuous_iff_open T S e).2 (λ U ↦ (h U).1)).
Defined.

Definition homeomorphism_iff_closed {X Y} (d : DNE) (T : Topology X) (S : Topology Y) (e : X ≃ Y) :
  (continuous T S e × continuous S T (eqvInv e)) ↔
    (∏ V, closed T V ↔ closed S (direct_image e V)).
Proof.
  pose (E := equiv_subsets e). refine '(_, _).
  - intros [c back] V. refine '(((inverse_continuous_iff_closed d T S e).1 back V), _).
    intro v. exact (transport (λ U ↦ hprop (closed T U)) (eqvUnit E V)⁻¹%_eq (closed_preimages c _ v)).
  - intro h. refine '(_, _).
    + apply (continuous_of_closed_preimages d). intros V v. apply ((h _).2).
      exact (transport (λ U ↦ hprop (closed S U)) (eqvCounit E V)⁻¹%_eq v).
    + exact ((inverse_continuous_iff_closed d T S e).2 (λ V ↦ (h V).1)).
Defined.

Definition homeomorphism_opens {X Y} {T : Topology X} {S : Topology Y} (H : Homeomorphism T S) :
  (∑ U, is_open T U) ≃ (∑ V, is_open S V) :=
  sigma_map_equiv (equiv_subsets (homeo_equiv H)) (λ U ↦ iff_hprop_eq_equiv _ _
    ((homeomorphism_iff_opens T S (homeo_equiv H)).1 (homeo_continuous H,homeo_inverse_continuous H) U)).

Definition homeomorphism_closed_sets {X Y} {T : Topology X} {S : Topology Y}
  (H : Homeomorphism T S) : (∑ U, closed T U) ≃ (∑ V, closed S V).
Proof.
  pose (E := equiv_subsets (homeo_equiv H)). apply (sigma_map_equiv E).
  intro U. apply (iff_hprop_eq_equiv (closed T U) (closed S (E U))). refine '(_, _).
  - exact (closed_of_inverse_continuous (homeo_equiv H) (homeo_inverse_continuous H) U).
  - intro v. exact (transport (λ V ↦ hprop (closed T V)) (eqvUnit E U)⁻¹%_eq
      (closed_preimages (homeo_continuous H) _ v)).
Defined.

Definition homeomorphism_iff_closure {X Y} (d : DNE) {T : Topology X} {S : Topology Y}
  (I : Interiors T) (K : Interiors S) (e : X ≃ Y) :
  (continuous T S e × continuous S T (eqvInv e)) ↔
  (∏ A, direct_image e (closure I A) = closure K (direct_image e A)).
Proof.
  refine '(_, _).
  - intros [c back] A. apply subset_ext.
    + exact (closure_image I K c A).
    + apply (closure_least d K ((inverse_continuous_iff_closed d T S e).1 back _ (closure_closed d I A))).
      apply ((image_preimage e _ _).2). intros x a. exact (image_intro e _ x (closure_above I A x a)).
  - intro h. refine '(_, _).
    + exact (continuous_of_closure_image d I K e (λ A ↦ mem_path (h A))).
    + apply ((inverse_continuous_iff_closed d T S e).2). intros V v. apply ((closure_fixed d K _).2).
      exact ((h V)⁻¹ · ap (direct_image e) ((closure_fixed d I V).1 v))%_eq.
Defined.

Section Image.
  Context {X Y : Type} (sy : isSet Y) (f : X → Y) (inj : injective f).
  Local Definition fiber_point (w : image f) : Fiber.Fiber f w.1 :=
    PropTrunc_rec (prop_of_paths_contr (injective_embedding_set f inj sy w.1)) (id _) w.2.
  Local Definition inverse (w : image f) := Fiber.pt (fiber_point w).

  Definition equiv_onto_image : X ≃ image f.
  Proof.
    apply qinvmap_to_equiv. refine '{| qim_map := corestrict_image f; qim_inv := inverse;
      qim_unit := _; qim_counit := _ |}.
    - intro x. exact ((inj _ x (Fiber.eq (fiber_point (corestrict_image f x))))⁻¹%_eq).
    - intro w. exact (eqvInv (sigma_subtype_paths (λ y ↦ isprop (image_pred f y))
        (corestrict_image f (inverse w)) w) (Fiber.eq (fiber_point w))).
  Defined.
End Image.

Definition embedding_onto_image {X Y} (sy : isSet Y) {T : Topology X} {S : Topology Y}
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
    exact (h x · eqvInv (sigma_subtype_paths (λ y ↦ isprop (image_pred f y))
      (corestrict_image f x) (corestrict_image f z)) p · (h z)⁻¹)%_eq.
  - refine '(_, _).
    + pose (c := (induced_universal (induced_topology S f) S Sig.pr1 (corestrict_image f)).2
        (induced_continuous S f)).
      exact (continuous_homotopy (λ x ↦ ((eqvUnit e x) · ap (eqvInv e) (h x))⁻¹%_eq)
        (continuous_compose c (homeo_inverse_continuous H))).
    + exact (continuous_compose (continuous_homotopy h (homeo_continuous H)) (induced_continuous S Sig.pr1)).
Defined.

