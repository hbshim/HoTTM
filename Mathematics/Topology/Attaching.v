(** * Attaching along a closed subspace *)
From HoTTM.Mathematics.Topology Require Export Quotients Homeomorphisms.
From HoTTM.Mathematics Require Import DependentSums MapRelations.
Local Open Scope subset_scope.

Definition binary_sum_topology {X Y} (T : Topology X) (S : Topology Y) : Topology (X + Y).
Proof.
  refine 'Topology.literal {| is_open := λ U ↦ and (is_open T (preimage Sum.inl U)) (is_open S (preimage Sum.inr U));
    open_full := (open_full T,open_full S);
    open_meet := λ U V u v ↦ (open_meet T u.1 v.1,open_meet S u.2 v.2); open_local := _ |}.
  intros U l. refine '(_, _).
  - apply (open_local T). intros x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (l (Sum.inl x) a)).
    intros [G [g [b s]]]. exact (local_intro (U := preimage Sum.inl U) g.1 b (λ y ↦ s (Sum.inl y))).
  - apply (open_local S). intros x a. refine '(PropTrunc_rec prop_trunc_is_prop _ (l (Sum.inr x) a)).
    intros [G [g [b s]]]. exact (local_intro (U := preimage Sum.inr U) g.2 b (λ y ↦ s (Sum.inr y))).
Defined.

Inductive attaching_relation {X Y} {A : Subset X} (f : (∑ x, A x) → Y) :
  X + Y → X + Y → Type :=
| attach_edge : ∏ a, attaching_relation f (Sum.inl a.1) (Sum.inr (f a)).

Section Attaching.
  Context {X Y : Type} (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x, A x) → Y).
  Let R := attaching_relation f.
  Definition attaching_space := SetQuotient R.
  Let q : X + Y → attaching_space := @quot _ R.
  Definition attaching_topology : Topology attaching_space := final_topology (binary_sum_topology T S) q.
  Let H := attaching_topology.
  Definition inl (x : X) := q (Sum.inl x).
  Definition inr (y : Y) := q (Sum.inr y).
  (* The two canonical maps agree on the attaching subspace. *)
  Definition cocone (a : ∑ x, A x) : inl a.1 = inr (f a) :=
    Quotient.cocone (attach_edge f a).
  Definition attach_outside (z : ∑ x, complement A x) := inl z.1.

  (** Compatible predicates descend to the set quotient. Their restrictions
      to both summands compute on representatives. *)
  Definition attached_subset (U : Subset X) (V : Subset Y)
    (h : ∏ a : ∑ x, A x, U a.1 ↔ V (f a)) : Subset attaching_space.
  Proof.
    refine '(Quotient.rec R HProp subset_classifier_set (Sum.Sum_rect X Y (λ _ ↦ HProp) U V) _).
    intros z z' edge. elim edge using attaching_relation_rect. intro a. exact (hprop_ext _ _ (h a)).
  Defined.

  Definition right_injective (sy : is_set Y) : injective inr.
  Proof.
    intros y z p.
    pose (V := λ w ↦ HProp.literal {| carrier := y = w; witness := sy y w |}).
    pose (U := λ x ↦ exists_merely (λ a : A x ↦ y = f (x,a))).
    assert (h : ∏ w : ∑ x, A x, U w.1 ↔ V (f w)).
    { intros [x a]. refine '(_, _).
      - intro t. refine '(PropTrunc_rec (sy y (f (x,a))) _ t). intros [b e].
        exact (e · ap (λ r ↦ f (x,r)) (HProp.witness (A x) b a))%_eq.
      - intro e. exact (ptr (@Sig.pair _ (λ r ↦ y = f (x,r)) a e)). }
    exact (transport (λ w ↦ HProp.carrier (attached_subset U V h w)) p (refl y)).
  Defined.

  Definition outside_injective (sx : is_set X) : injective attach_outside.
  Proof.
    intros [x n] [y m] p. apply (Equiv.inverse (subtype_eq_equiv (λ z ↦ HProp.witness (complement A z)) _ _)).
    pose (U := λ z ↦ HProp.literal {| carrier := x = z; witness := sx x z |}).
    assert (h : ∏ a : ∑ z, A z, U a.1 ↔ empty (f a)).
    { intros [z a]. refine '(_, initial_to _). intro e.
      exact (n (transport (λ w ↦ HProp.carrier (A w)) e⁻¹%_eq a)). }
    exact (transport (λ w ↦ HProp.carrier (attached_subset U empty h w)) p (refl x)).
  Defined.

  Definition right_continuous : continuous S H inr := λ U o ↦ o.2.
  Definition left_continuous : continuous T H inl := λ U o ↦ o.1.

  Definition right_image_closed (closed_A : closed T A) : closed H (image_pred inr).
  Proof.
    pose (D := attached_subset A full (λ a ↦ (λ _ ↦ One.pt,λ _ ↦ a.2))).
    assert (p : D = image_pred inr).
    { apply subset_ext.
      - refine '(quotient_ind_prop (λ z ↦ forall_hprop (λ _ : D z ↦ image_pred inr z)) _).
        intros [x|y].
        + intro a. exact (ptr {| Fiber.point := f (x,a); Fiber.eq := (cocone (x,a))⁻¹%_eq |}).
        + intro u. exact (ptr {| Fiber.point := y; Fiber.eq := refl _ |}).
      - intros z e. refine '(PropTrunc_rec (HProp.witness (D z)) _ e). intros [y t].
        exact (transport (λ w ↦ HProp.carrier (D w)) t One.pt). }
    exact (transport (λ W ↦ HProp.carrier (closed H W)) p (closed_A,closed_full S)).
  Defined.

  Definition outside_image_open (closed_A : closed T A) : is_open H (image_pred attach_outside).
  Proof.
    pose (D := attached_subset (complement A) empty (λ a ↦ (λ n ↦ n a.2,initial_to _))).
    assert (p : D = image_pred attach_outside).
    { apply subset_ext.
      - refine '(quotient_ind_prop (λ z ↦ forall_hprop (λ _ : D z ↦ image_pred attach_outside z)) _).
        intros [x|y].
        + intro n. exact (ptr {| Fiber.point := (x,n); Fiber.eq := refl _ |}).
        + intro v. exact (initial_to _ v).
      - intros z e. refine '(PropTrunc_rec (HProp.witness (D z)) _ e). intros [[x n] t].
        exact (transport (λ w ↦ HProp.carrier (D w)) t n). }
    exact (transport (λ W ↦ HProp.carrier (is_open H W)) p (closed_A,open_empty S)).
  Defined.

  Definition right_embedding (sy : is_set Y) (I : InteriorOn T) (c : continuous (subspace T A) S f) :
    embedding S H inr.
  Proof.
    refine '(right_injective sy, _). refine '(_, _).
    - intros V v. refine '(PropTrunc_rec (HProp.witness (is_open (induced_topology H inr) V)) _
        ((relative_open_trace T A I _).1 (c V v))). intros [G [g p]].
      pose (D := attached_subset G V (λ a ↦ (mem_eq p a,mem_eq p⁻¹%_eq a))).
      exact (induced_continuous H inr D (g,v)).
    - exact right_continuous.
  Defined.

  Definition outside_embedding (sx : is_set X) (closed_A : closed T A) :
    embedding (subspace T (complement A)) H attach_outside.
  Proof.
    refine '(outside_injective sx, _). refine '(_, _).
    - intros V v. pose (G := relative_extension (complement A) V).
      pose (p := extension_trace (complement A) V).
      pose (g := open_in_open_subspace (U := G) closed_A
        (transport (λ W ↦ HProp.carrier (is_open (subspace T (complement A)) W)) p⁻¹%_eq v)).
      pose (D := attached_subset (complement A ∩ G) empty (λ a ↦ (λ w ↦ w.1 a.2,initial_to _))).
      assert (e : preimage attach_outside D = V).
      { apply subset_ext.
        - intros [x n] w. exact (mem_eq p (x,n) w.2).
        - intros [x n] w. exact (n,mem_eq p⁻¹%_eq (x,n) w). }
      exact (transport (λ W ↦ HProp.carrier (is_open (induced_topology H attach_outside) W)) e
        (induced_continuous H attach_outside D (g,open_empty S))).
    - exact (continuous_restriction left_continuous (complement A)).
  Defined.

  Definition right_homeomorphism (sy : is_set Y) (I : InteriorOn T) (c : continuous (subspace T A) S f) :=
    embedding_onto_image (quotient_is_set R) (right_embedding sy I c).
  Definition outside_homeomorphism (sx : is_set X) (closed_A : closed T A) :=
    embedding_onto_image (quotient_is_set R) (outside_embedding sx closed_A).
End Attaching.

Derive Branches attaching_relation.
