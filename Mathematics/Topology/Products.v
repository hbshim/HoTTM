(** * Products, evaluation and functional separation *)
From HoTTM.Mathematics.Topology Require Export Subspaces Neighborhoods.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition rectangle {X Y} (U : Subset X) (V : Subset Y) : Subset (X × Y) :=
  λ z ↦ and (U z.1) (V z.2).

Section BinaryProduct.
  Context {X Y : Type} (T : Topology X) (S : Topology Y).
  Let rectangles := λ ij : (∑ U : Subset X, is_open T U) × (∑ V : Subset Y, is_open S V) ↦
    rectangle ij.1.1 ij.2.1.
  Definition binary_product : Topology (X × Y).
  Proof.
    apply (basis_topology rectangles).
    - intro z. apply ptr. refine '(@Sig.pair _ _ ((@Sig.pair _ (λ U ↦ HProp.carrier (is_open T U)) full (open_full T)),
        (@Sig.pair _ (λ V ↦ HProp.carrier (is_open S V)) full (open_full S))) (One.pt,One.pt)).
    - intros [[U u] [V v]] [[G g] [H h]] z a b.
      refine '(basic_intro rectangles ((@Sig.pair _ (λ W ↦ HProp.carrier (is_open T W)) (U ∩ G) (open_meet T u g)),
        (@Sig.pair _ (λ W ↦ HProp.carrier (is_open S W)) (V ∩ H) (open_meet S v h))) _ _).
      + exact ((a.1,b.1),(a.2,b.2)).
      + intros w t. exact ((t.1.1,t.2.1),(t.1.2,t.2.2)).
  Defined.
  Definition rectangle_open {U : Subset X} {V : Subset Y} (u : is_open T U) (v : is_open S V) :
    is_open binary_product (rectangle U V) :=
    member_basic_open rectangles ((@Sig.pair _ _ U u),(@Sig.pair _ _ V v)).

End BinaryProduct.

(** @math [7.2.20] Maps into a product are continuous exactly when both coordinates are. *)
Definition binary_product_universal {X Y W} (T : Topology X) (S : Topology Y) (R : Topology W) (f : W → X × Y) :
  continuous R (binary_product T S) f ↔ (continuous R T (Sig.pr1 ∘ f) × continuous R S (Sig.pr2 ∘ f)).
Proof.
  refine '(_, _).
  - intro c. refine '(_, _).
    + intros U u. apply (open_local R). intros w a.
      exact (local_intro (U := preimage (Sig.pr1 ∘ f) U) (c _ (rectangle_open T S u (open_full S)))
        (a,One.pt) (λ _ t ↦ t.1)).
    + intros V v. apply (open_local R). intros w a.
      exact (local_intro (U := preimage (Sig.pr2 ∘ f) V) (c _ (rectangle_open T S (open_full T) v))
        (One.pt,a) (λ _ t ↦ t.2)).
  - intros [a b] U o. apply (open_local R). intros w u.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (o (f w) u)). intros [[[G g] [H h]] [v s]].
    exact (local_intro (U := preimage f U) (open_meet R (a G g) (b H h)) v (λ t ↦ s (f t))).
Defined.

Section Product.
  Context {J : Type} {Y : J → Type} (S : ∏ j, Topology (Y j)).
  Let P := ∏ j, Y j.
  Definition projection_continuous j : continuous (product_topology S) (S j) (λ y : P ↦ y j) :=
    initial_maps_continuous S _ j.

  Definition box (U : ∏ j, Subset (Y j)) : Subset P := λ y ↦ forall_hprop (λ j ↦ U j (y j)).
  Definition box_topology : Topology P.
  Proof.
    pose (B := λ i : ∑ U : ∏ j, Subset (Y j), ∏ j, is_open (S j) (U j) ↦ box i.1).
    apply (basis_topology B).
    - intro y. apply ptr. refine '(@Sig.pair _ _ (@Sig.pair _
        (λ U : ∏ j, Subset (Y j) ↦ ∏ j, is_open (S j) (U j)) (λ j ↦ full) (λ j ↦ open_full (S j))) _).
      exact (λ _ ↦ One.pt).
    - intros [U u] [V v] y a b.
      pose (m := @Sig.pair _ (λ W : ∏ j, Subset (Y j) ↦ ∏ j, is_open (S j) (W j))
        (λ j ↦ U j ∩ V j) (λ j ↦ open_meet (S j) (u j) (v j))).
      exact (basic_intro B (U := box U ∩ box V) m (λ j ↦ (a j,b j))
        (λ z t ↦ (λ j ↦ (t j).1, λ j ↦ (t j).2))).
  Defined.

  Definition box_open (U : ∏ j, Subset (Y j)) (u : ∏ j, is_open (S j) (U j)) :
    is_open box_topology (box U) :=
    member_basic_open (λ i : ∑ V : ∏ j, Subset (Y j), ∏ j, is_open (S j) (V j) ↦ box i.1)
      (@Sig.pair _ _ U u).

  (* Fix the product topology once, with its own subbasis and openness levels. *)
  Let T := product_topology S.

  Section Projection.
    Context (j : J) (sj : is_set J) (dec : ∏ i, (j = i) + ((j = i) → 0)).
    Definition coordinate_update (z : P) (v : Y j) (i : J) : Y i :=
      Sum.Sum_rect _ _ (λ _ ↦ Y i) (λ p ↦ transport Y p v) (λ _ ↦ z i) (dec i).
    Definition coordinate_update_at (z : P) (v : Y j) : coordinate_update z v j = v.
    Proof.
      unfold coordinate_update. elim (dec j) using Sum.Sum_rect.
      - intro p. exact (ap (λ t ↦ transport Y t v) (sj j j p (refl j))).
      - intro n. exact (initial_to _ (n (refl j))).
    Defined.
    Definition coordinate_update_original (z : P) : coordinate_update z (z j) = z.
    Proof.
      refine '(funext_equiv _ _ _). intro i. unfold coordinate_update. elim (dec i) using Sum.Sum_rect.
      - intro p. exact (apd z p).
      - intro n. exact (refl _).
    Defined.
    Definition change_coordinate (z : P) : continuous (S j) T (coordinate_update z).
    Proof.
      apply ((product_universal (S j) S _).2). intro i. unfold coordinate_update. elim (dec i) using Sum.Sum_rect.
      - intro p. revert i p. apply (eq_dom_rect j (λ i p ↦ continuous (S j) (S i) (transport Y p))).
        exact (continuous_id (S j)).
      - intro n. exact (continuous_constant (S j) (S i) (z i)).
    Defined.
    Definition projection_open : open_map T (S j) (λ z : P ↦ z j).
    Proof.
      intros U u. apply (open_local (S j)). intros y a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [[z b] p].
      refine '(transport (λ r ↦ HProp.carrier (neighborhood (S j) r (direct_image (λ w : P ↦ w j) U))) p _).
      refine '(local_intro (U := direct_image (λ w : P ↦ w j) U) (change_coordinate z U u) _ _).
      - exact (transport (λ t ↦ HProp.carrier (U t)) (coordinate_update_original z)⁻¹%_eq b).
      - intros t e. apply ptr. exact {| Fiber.point := (coordinate_update z t,e); Fiber.eq := coordinate_update_at z t |}.
    Defined.
  End Projection.

  Definition projection_open_classical (sj : is_set J) (j : J) :
    open_map T (S j) (λ z : P ↦ z j) :=
    projection_open j sj (λ i ↦ lem HProp.literal {| carrier := j = i; witness := sj j i |}).
End Product.

Definition evaluation {X J} {Y : J → Type} (f : ∏ j, X → Y j) (x : X) (j : J) := f j x.

Section Evaluation.
  Context {X J : Type} {Y : J → Type} (T : Topology X) (S : ∏ j, Topology (Y j))
    (f : ∏ j, X → Y j).
  Let W := initial_topology S f.
  Let P := product_topology S.
  Let e := evaluation f.

  Definition evaluation_induced :
    coarser (induced_topology P e) W × coarser W (induced_topology P e).
  Proof.
    refine '(_, _).
    - apply ((induced_universal W P e (id X)).2).
      exact ((product_universal W S e).2 (initial_maps_continuous S f)).
    - apply (initial_weakest _ S f). intro j.
      exact (continuous_compose (induced_continuous P e) (projection_continuous S j)).
  Defined.

  Definition evaluation_embedding :
    embedding T P e ↔ (injective e × (coarser T W × coarser W T)).
  Proof.
    refine '(_, _).
    - intros [inj [a c]]. refine '(inj, _). refine '((λ U o ↦ evaluation_induced.1 U (a U o)), _).
      exact (initial_weakest T S f ((product_universal T S e).1 c)).
    - intros [inj [a b]]. refine '(inj, _). refine '((λ U o ↦ evaluation_induced.2 U (a U o)), _).
      apply ((product_universal T S e).2). intros j U o. exact (b _ (initial_maps_continuous S f j U o)).
  Defined.

  Definition separates_points := ∏ x z : X, ((x = z) → 0) →
    exists_merely (λ j ↦ (f j x = f j z) → 0).

  Definition separates_iff_injective (sx : is_set X) (sy : ∏ j, is_set (Y j)) :
    separates_points ↔ injective e.
  Proof.
    refine '(_, _).
    - intros sep x z p. apply (dne HProp.literal {| carrier := _; witness := sx x z |}). intro n.
      refine '(PropTrunc_rec (HProp.witness empty_prop) _ (sep x z n)). intros [j k]. exact (k (happly p j)).
    - intros inj x z n. apply (dne (exists_merely (λ j ↦ (f j x = f j z) → 0))). intro no.
      apply n. apply inj. rewrite <- (funext _ _). intro j.
      apply (dne HProp.literal {| carrier := _; witness := sy j (f j x) (f j z) |}). intro k.
      exact (no (ptr (@Sig.pair _ (λ i ↦ (f i x = f i z) → 0) j k))).
  Defined.

  Definition separates_closed_sets := ∏ V : Subset X, closed T V → ∏ x, (V x → 0) →
    exists_merely (λ j ↦ closure (S j) (direct_image (f j) V) (f j x) → 0).

  Context (c : ∏ j, continuous T (S j) (f j)).

  Definition separates_closed_iff_basis :
    separates_closed_sets ↔ is_basis T (initial_subbasis S f).
  Proof.
    refine '(_, _).
    - intros sep U. refine '(_, _).
      + intros o x a. refine '(PropTrunc_rec prop_trunc_is_prop _
          (sep (complement U) (closed_complement T o) x (λ n ↦ n a))). intros [j n].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (exterior_of_not_closure n)). intros [G [g [b t]]].
        refine '(basic_intro (initial_subbasis S f) (U := U) (@Sig.pair _ _ j (@Sig.pair _ _ G g)) b _).
        intros y h. apply (dne (U y)). intro nu.
        exact (t _ h (image_intro (f j) (complement U) y nu)).
      + intro o. apply (open_local T). intros x a.
        refine '(PropTrunc_rec prop_trunc_is_prop _ (o x a)). intros [[j [G g]] [b s]].
        exact (local_intro (c j G g) b s).
    - intros base V v x n.
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((base (complement V)).1 v x n)).
      intros [[j [G g]] [b s]]. apply ptr. refine '(@Sig.pair _ _ j _).
      intro cl. apply ((closure_negative (S j) _ _).1 cl). refine '(interior_greatest (S j) (A := complement (direct_image (f j) V)) g _ _ b).
      intros y a im. refine '(PropTrunc_rec (HProp.witness empty_prop) _ im). intro w.
      exact (s (Fiber.point w).1 (transport (λ t ↦ HProp.carrier (G t)) (Fiber.eq w)⁻¹%_eq a) (Fiber.point w).2).
  Defined.

  Definition separating_initial (sep : separates_closed_sets) : coarser T W × coarser W T.
  Proof.
    refine '(_, _).
    - intros U o. apply (open_local W). intros x a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((separates_closed_iff_basis.1 sep U).1 o x a)).
      intros [[j [G g]] [b s]]. exact (local_intro (initial_maps_continuous S f j G g) b s).
    - exact (initial_weakest T S f c).
  Defined.

End Evaluation.

Definition separating_evaluation_embedding {X J} {Y : J → Type} (T : Topology X)
  (S : ∏ j, Topology (Y j)) (f : ∏ j, X → Y j)
  (c : ∏ j, continuous T (S j) (f j)) (sx : is_set X)
  (t1 : ∏ z, closed T (singleton sx z)) (sep : separates_closed_sets T S f) :
  embedding T (product_topology S) (evaluation f).
Proof.
  apply (evaluation_embedding T S f). refine '(_, _).
  - intros x z p. apply (dne HProp.literal {| carrier := _; witness := sx x z |}). intro n.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ (sep (singleton sx z) (t1 z) x n)). intros [j dis].
    apply dis. refine '(closure_above (S j) _ _ _). apply ptr.
    exact {| Fiber.point := (z,refl z); Fiber.eq := (happly p j)⁻¹%_eq |}.
  - exact (separating_initial T S f c sep).
Defined.

