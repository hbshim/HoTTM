(** * Quotient spaces, decompositions and disjoint unions *)
From HoTTM.Mathematics.Topology Require Export Subspaces.
Local Open Scope subset_scope.

Definition is_quotient_map {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  surjective f × (∏ V, is_open S V ↔ is_open T (preimage f V)).

Definition quotient_space {X Y} (T : Topology X) (f : X → Y) (onto : surjective f) :
  is_quotient_map T (final_topology T f) f := (onto,λ V ↦ (id _,id _)).

(** @math [7.2.30] Test a map out of a quotient before passage to the quotient. *)
Definition quotient_universal {X Y Z} {T : Topology X} {S : Topology Y} {R : Topology Z}
  {f : X → Y} (q : is_quotient_map T S f) (g : Y → Z) :
  continuous S R g ↔ continuous T R (g ∘ f) :=
  (λ c V v ↦ (q.2 _).1 (c V v), λ c V v ↦ (q.2 _).2 (c V v)).

Definition image_of_preimage {X Y} (f : X → Y) (onto : surjective f) (V : Subset Y) :
  direct_image f (preimage f V) = V.
Proof.
  apply subset_ext.
  - exact ((image_preimage f _ _).2 (subset_refl _)).
  - intros y a. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x p].
    apply ptr. exact {| Fiber.point := (x,transport (λ z ↦ HProp.carrier (V z)) p⁻¹%_eq a); Fiber.eq := p |}.
Defined.

(** The truncation level of surjectivity is independent of the topology witnesses. *)
Definition open_surjection_quotient {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (onto : surjective f) (c : continuous T S f) (o : open_map T S f) : is_quotient_map T S f :=
  (onto,λ V ↦ (c V,λ v ↦ transport (λ U ↦ HProp.carrier (is_open S U)) (image_of_preimage f onto V)
    (o (preimage f V) v))).

Definition closed_surjection_quotient {X Y}
  {T : Topology X} {S : Topology Y} {f : X → Y}
  (onto : surjective f) (c : continuous T S f) (k : closed_map T S f) : is_quotient_map T S f.
Proof.
  refine '(onto, _). intro V. refine '(c V, _). intro v.
  pose (p := image_of_preimage f onto (complement V)).
  pose (a := k _ (closed_complement T v)).
  exact (transport (λ W ↦ HProp.carrier (is_open S W)) (ap complement p · complement_involution V)%_eq a).
Defined.

(** The unique block is the center of a contractible type. This permits
    projecting its index without choosing any representative of the block. *)
Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive Decomposition (X J : Type) :=
  block : J → Subset X;
  block_inhabited : ∏ j, exists_merely (λ x ↦ block j x);
  unique_block : ∏ x, is_contractible (∑ j, block j x).
Local Set Polymorphic Inductive Cumulativity.
Export Decomposition (Decomposition(..), block_pred, block_inhabited_pred).
Notation block := Decomposition.block (only parsing).
Notation block_inhabited := Decomposition.block_inhabited (only parsing).
Notation unique_block := Decomposition.unique_block (only parsing).
Arguments block {X J} _ _.
Arguments block_inhabited {X J} _ _.
Arguments unique_block {X J} _ _.

Definition decomposition_map {X J} (D : Decomposition X J) (x : X) := (unique_block D x).1.1.

Definition block_fiber {X J} (D : Decomposition X J) (j : J) (x : X) :
  block D j x ↔ (decomposition_map D x = j) :=
  (λ a ↦ ap Sig.pr1 ((unique_block D x).2 (j,a)),
   λ p ↦ transport (λ i ↦ HProp.carrier (block D i x)) p (unique_block D x).1.2).

Definition decomposition_surjective {X J} (D : Decomposition X J) : surjective (decomposition_map D).
Proof.
  intro j. refine '(PropTrunc_rec prop_trunc_is_prop _ (block_inhabited D j)). intros [x a].
  exact (ptr {| Fiber.point := x; Fiber.eq := (block_fiber D j x).1 a |}).
Defined.

Definition decomposition_topology {X J} (T : Topology X) (D : Decomposition X J) :=
  final_topology T (decomposition_map D).

Definition decomposition_preimage {X J} (D : Decomposition X J) (U : Subset J) :
  preimage (decomposition_map D) U = indexed_union (λ w : ∑ j, U j ↦ block D w.1).
Proof.
  apply subset_ext.
  - intros x a. exact (union_intro (λ w : ∑ j, U j ↦ block D w.1)
      (decomposition_map D x,a) x (unique_block D x).1.2).
  - intros x t. refine '(PropTrunc_rec (HProp.witness (U (decomposition_map D x))) _ t).
    intros [[j a] b]. exact (transport (λ i ↦ HProp.carrier (U i)) ((block_fiber D j x).1 b)⁻¹%_eq a).
Defined.

Definition image_meets_block {X J} (D : Decomposition X J) (A : Subset X) (j : J) :
  direct_image (decomposition_map D) A j ↔ exists_merely (λ x ↦ A x × block D j x).
Proof.
  refine '(_, _).
  - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [[x a] p].
    exact (ptr (@Sig.pair _ (λ x ↦ A x × block D j x) x (a,(block_fiber D j x).2 p))).
  - intro w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [x [a b]].
    exact (ptr {| Fiber.point := (x,a); Fiber.eq := (block_fiber D j x).1 b |}).
Defined.

Definition fiber_decomposition {X Y} (sy : is_set Y) (f : X → Y) (onto : surjective f) : Decomposition X Y.
Proof.
  refine 'Decomposition.literal {| block := λ y x ↦ HProp.literal {| carrier := f x = y; witness := sy (f x) y |}; block_inhabited := _; unique_block := _ |}.
  - intro y. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x p].
    exact (ptr (@Sig.pair _ (λ a ↦ f a = y) x p)).
  - intro x. refine '(@Sig.pair _ _ (@Sig.pair _ (λ y ↦ f x = y) (f x) (refl _)) _).
    intros [y p]. revert y p. apply (eq_dom_rect (f x) (λ y p ↦
      @Sig.pair _ (λ t ↦ f x = t) (f x) (refl _) = @Sig.pair _ (λ t ↦ f x = t) y p)).
    exact (refl _).
Defined.
Definition identification_topology {X} (T : Topology X) (R : EndoRelation X) :=
  final_topology T (@quot X R).

Definition identification_quotient {X} (T : Topology X) (R : EndoRelation X) :
  is_quotient_map T (identification_topology T R) (@quot X R) :=
  quotient_space T _ (quotient_surjective R).


Definition final_homeomorphism {X Y Z} (T : Topology X) (p : X → Y) (q : X → Z)
  (e : Y ≃ Z) (h : (e ∘ p) ∼ q) : Homeomorphism (final_topology T p) (final_topology T q).
Proof.
  refine 'Homeomorphism.literal {| homeo_equiv := e; homeo_continuous := _; homeo_inverse_continuous := _ |}.
  - apply ((final_universal T _ p (Equiv.map e)).2).
    exact (continuous_of_pt_eq (λ x ↦ (h x)⁻¹%_eq) (final_continuous T q)).
  - apply ((final_universal T _ q (Equiv.inverse e)).2).
    exact (continuous_of_pt_eq (λ x ↦ (Equiv.unit e (p x) · ap (Equiv.inverse e) (h x))%_eq)
      (final_continuous T p)).
Defined.

Local Definition equiv_from_fibers {A B} (f : A → B)
  (inj : ∏ x z, f x = f z → x = z) (w : ∏ y, Fiber.Fiber f y) : A ≃ B :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := f; inverse := λ y ↦ Fiber.point (w y);
    unit := λ x ↦ (inj _ x (Fiber.eq (w (f x))))⁻¹%_eq;
    counit := λ y ↦ Fiber.eq (w y) |}.

Section FiberDecomposition.
  Context {X Y : Type} (sy : is_set Y) (f : X → Y) (onto : surjective f).
  Let R x x' := f x = f x'.
  Let Q := SetQuotient R.
  Let k : Q → Y := quotient_factor_map sy f R (λ _ _ r ↦ r).
  Let inject : ∏ z w : Q, k z = k w → z = w :=
    quotient_factor_injective sy f R (λ _ _ r ↦ r) (λ _ _ p ↦ p).
  Local Definition representative (y : Y) : Fiber.Fiber k y :=
    PropTrunc_rec (quotient_factor_embedding sy f R (λ _ _ r ↦ r) (λ _ _ p ↦ p) y)
      (λ w : Fiber.Fiber f y ↦ {| Fiber.point := quot (Fiber.point w); Fiber.eq := Fiber.eq w |}) (onto y).

  Definition fiber_decomposition_equiv : Q ≃ Y :=
    equiv_from_fibers k inject representative.

  Definition fiber_decomposition_homeomorphism (T : Topology X) :
    Homeomorphism (identification_topology T R) (final_topology T f) :=
    final_homeomorphism T (@quot X R) f fiber_decomposition_equiv (λ _ ↦ refl _).
End FiberDecomposition.

Definition saturated {X Y} (f : X → Y) (A : Subset X) :=
  ∏ x z, f x = f z → A x → A z.

Definition contains_fiber {X Y} (f : X → Y) (y : Y) (U : Subset X) :=
  ∏ x, f x = y → U x.

Definition saturated_fiber {X Y} {f : X → Y} {A : Subset X} (s : saturated f A) (y : Y) :
  contains_fiber f y A + contains_fiber f y (complement A).
Proof.
  elim (lem (direct_image f A y)) using Sum.Sum_rect.
  - intro w. apply Sum.inl. intros z p. refine '(PropTrunc_rec (HProp.witness (A z)) _ w). intros [[x a] q].
    exact (s x z (q · p⁻¹)%_eq a).
  - intro n. apply Sum.inr. intros z p a. exact (n (ptr {| Fiber.point := (z,a); Fiber.eq := p |})).
Defined.

Definition saturated_image_meet {X Y} (f : X → Y) {S : Subset X} (sat : saturated f S) (A : Subset X) :
  direct_image f (S ∩ A) = direct_image f S ∩ direct_image f A.
Proof.
  apply subset_ext.
  - intros y w. exact (image_monotone f (A := S ∩ A) (B := S) (λ _ b ↦ b.1) y w,
      image_monotone f (A := S ∩ A) (B := A) (λ _ b ↦ b.2) y w).
  - intros y w. refine '(PropTrunc_rec prop_trunc_is_prop _ w.1). intros [[x s] p].
    refine '(PropTrunc_rec prop_trunc_is_prop _ w.2). intros [[z a] q].
    exact (ptr {| Fiber.point := (z,(sat x z (p · q⁻¹)%_eq s,a)); Fiber.eq := q |}).
Defined.

Definition upper_semicontinuous {X Y} (T : Topology X) (f : X → Y) :=
  ∏ y U, is_open T U → contains_fiber f y U →
    PropTrunc (∑ V : Subset X, is_open T V × (saturated f V × (contains_fiber f y V × (V ⊆ U)))).

Definition closed_iff_upper_semicontinuous {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (q : is_quotient_map T S f) : closed_map T S f ↔ upper_semicontinuous T f.
Proof.
  refine '(_, _).
  - intros k y U o contains.
    pose (W := complement (direct_image f (complement U))).
    pose (w := k _ (closed_complement T o)).
    apply ptr. refine '(@Sig.pair _ _ (preimage f W) _). refine '((q.2 W).1 w, _).
    refine '((λ x z p ↦ transport (λ t ↦ HProp.carrier (W t)) p), _). refine '(_, _).
    + intros x p t. refine '(PropTrunc_rec (HProp.witness empty_prop) _ t).
      intro u. exact ((Fiber.point u).2 (contains (Fiber.point u).1 (Fiber.eq u · p)%_eq)).
    + intros x n. apply (dne (U x)). intro a. exact (n (image_intro f (complement U) x a)).
  - intros h C c. apply ((q.2 (complement (direct_image f C))).2).
    apply (open_local T). intros x n.
    assert (u : contains_fiber f (f x) (complement C)).
    { intros z p a. apply n. exact (ptr {| Fiber.point := (z,a); Fiber.eq := p |}). }
    refine '(PropTrunc_rec prop_trunc_is_prop _ (h (f x) (complement C) c u)).
    intros [V [v [sat [fiber s]]]]. refine '(local_intro (U := preimage f (complement (direct_image f C)))
      v (fiber x (refl _)) _). intros z a im.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ im). intro t.
    exact (s (Fiber.point t).1 (sat z (Fiber.point t).1 (Fiber.eq t)⁻¹%_eq a) (Fiber.point t).2).
Defined.

Definition sum_topology {J} {X : J → Type} (T : ∏ j, Topology (X j)) : Topology (∑ j, X j).
Proof.
  refine 'Topology.literal {| is_open := λ U ↦ forall_hprop (λ j ↦ is_open (T j) (preimage (Sig.pair j) U));
    open_full := λ j ↦ open_full (T j); open_meet := λ U V u v j ↦ open_meet (T j) (u j) (v j);
    open_local := _ |}.
  intros U l j. apply (open_local (T j)). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (l (j,x) a)). intros [V [v [b s]]].
  exact (local_intro (U := preimage (Sig.pair j) U) (v j) b (λ y ↦ s (j,y))).
Defined.

Definition sum_universal {J} {X : J → Type} (T : ∏ j, Topology (X j)) {Z} (S : Topology Z)
  (f : (∑ j, X j) → Z) : continuous (sum_topology T) S f ↔ (∏ j, continuous (T j) S (λ x ↦ f (j,x))) :=
  (λ c j U o ↦ c U o j, λ c U o j ↦ c j U o).

