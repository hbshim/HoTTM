(** * Compact subsets, filters and products *)
From HoTTM.Mathematics.Topology Require Export Covers MaximalFilters.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition compact {X} (T : Topology X) (A : Subset X) :=
  ∏ J (B : J → Subset X), (∏ i, is_open T (B i)) → covers A B → finite_subcover A B.
Definition compact_space {X} (T : Topology X) := compact T full.
Definition countably_compact {X} (T : Topology X) :=
  ∏ B : ℕ → Subset X, open_cover T B → finite_subcover full B.
Definition filter_compact {X} (T : Topology X) :=
  ∏ F, exists_merely (λ x ↦ filter_cluster T F x).
Definition ultra_compact {X} (T : Topology X) :=
  ∏ F, ultrafilter F → exists_merely (λ x ↦ filter_limit T F x).

Definition compact_empty {X} (T : Topology X) : compact T empty.
Proof. intros J B o c. apply ptr. refine '(@Sig.pair _ _ meet_unit _). exact (λ _ ↦ initial_to _). Defined.

Definition compact_singleton {X} (s : is_set X) (T : Topology X) (x : X) :
  compact T (singleton s x).
Proof.
  intros J B o c. refine '(PropTrunc_rec prop_trunc_is_prop _ (c x (refl _))). intros [i a].
  apply ptr. refine '(@Sig.pair _ _ (meet_generator i) _). intros y e.
  exact (transport (λ t ↦ HProp.carrier (B i t)) e⁻¹%_eq a).
Defined.

Definition compact_join {X} {T : Topology X} {A B : Subset X} (a : compact T A) (b : compact T B) :
  compact T (A ∪ B).
Proof.
  intros J U o c. refine '(PropTrunc_rec prop_trunc_is_prop _ (a J U o (λ x t ↦ c x (ptr (Sum.inl t))))).
  intros [m s]. refine '(PropTrunc_rec prop_trunc_is_prop _ (b J U o (λ x t ↦ c x (ptr (Sum.inr t))))).
  intros [n t]. apply ptr. refine '(@Sig.pair _ _ (meet_pair m n) _). intros x w.
  refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [u|v].
  - exact (ptr (Sum.inl (s x u))).
  - exact (ptr (Sum.inr (t x v))).
Defined.

(** @math [7.4.10] A continuous image of a compact subset is compact. *)
Definition compact_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) {A : Subset X} (a : compact T A) : compact S (direct_image f A).
Proof.
  intros J B o v. refine '(PropTrunc_rec prop_trunc_is_prop _ (a J (λ j ↦ preimage f (B j))
    (λ j ↦ c _ (o j)) (λ x t ↦ v _ (image_intro f A x t)))). intros [m s].
  apply ptr. refine '(@Sig.pair _ _ m _). exact ((image_preimage _ _ _).2 (λ x t ↦ finite_join_map f B m x (s x t))).
Defined.

Definition compact_surjection {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (onto : surjective f) (a : compact_space T) : compact_space S.
Proof.
  intros J B o v. refine '(PropTrunc_rec prop_trunc_is_prop _
    (compact_image c a J B o (λ y _ ↦ v y One.pt))). intros [m s].
  apply ptr. refine '(@Sig.pair _ _ m _). intros y _.
  refine '(PropTrunc_rec (HProp.witness (finite_join B m y)) _ (onto y)). intros [x e].
  exact (s _ (ptr {| Fiber.point := (x,One.pt); Fiber.eq := e |})).
Defined.

(** Even when B has large membership, we can cover its exterior by
    small open tests. Delete these tests from a finite subcover of A. *)
Definition compact_of_closure_fixed {X} {T : Topology X} {A B : Subset X}
  (a : compact T A) (b : closure T B ⊆ B) (s : B ⊆ A) : compact T B.
Proof.
  intros J U o c.
  pose (I := ∑ G, is_open T G × (G ⊆ complement B)).
  pose (V := λ i : J + I ↦ @Sum.Sum_rect J I (λ _ ↦ Subset X) U Sig.pr1 i).
  assert (v : ∏ i, is_open T (V i)). { intros [i|g]. exact (o i). exact g.2.1. }
  assert (k : covers A V).
  { intros x h. elim (lem (B x)) using Sum.Sum_rect.
    - intro t. refine '(PropTrunc_rec prop_trunc_is_prop _ (c x t)). intros [j w].
      apply ptr. exact (@Sig.pair _ _ (Sum.inl j) w).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _
        (exterior_of_not_closure (T := T) (A := B) (x := x) (λ p ↦ n (b x p)))).
      intros [G [g [w t]]]. apply ptr. exact (@Sig.pair _ _ (Sum.inr (G,(g,t))) w). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ (a _ V v k)). intros [m l].
  assert (d : exists_merely (λ n ↦ (B ∩ finite_join V m) ⊆ finite_join U n)).
  { clear l. elim m using FiniteMeet_rect.
    - apply ptr. refine '(@Sig.pair _ _ meet_unit _). exact (λ _ w ↦ w.2).
    - intros [i|e].
      + apply ptr. refine '(@Sig.pair _ _ (meet_generator i) _). exact (λ _ w ↦ w.2).
      + apply ptr. refine '(@Sig.pair _ _ meet_unit _). exact (λ x w ↦ e.2.2 x w.2 w.1).
    - intros i p j q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [r f].
      refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [t g].
      apply ptr. refine '(@Sig.pair _ _ (meet_pair r t) _). intros y w.
      refine '(PropTrunc_rec prop_trunc_is_prop _ w.2). intros [u|z].
      + exact (ptr (Sum.inl (f y (w.1,u)))).
      + exact (ptr (Sum.inr (g y (w.1,z)))). }
  refine '(PropTrunc_rec prop_trunc_is_prop _ d). intros [n r].
  apply ptr. refine '(@Sig.pair _ _ n _). exact (λ x t ↦ r x (t,l x (s x t))).
Defined.

Definition compact_closed_subset {X} {T : Topology X} {A B : Subset X}
  (a : compact T A) (b : closed T B) (s : B ⊆ A) : compact T B :=
  compact_of_closure_fixed a (closure_of_closed b) s.

Definition compact_closure_in {X} {T : Topology X} {A K : Subset X}
  (k : compact T K) (s : closure T A ⊆ K) : compact T (closure T A) :=
  compact_of_closure_fixed k (mem_eq (closure_idempotent T A)) s.

Definition closed_compact {X} {T : Topology X} (k : compact_space T) {B : Subset X}
  (b : closed T B) : compact T B := compact_closed_subset k b (λ _ _ ↦ One.pt).

(** @math [7.4.80] On a compact space every filter has a cluster point, merely. *)
Definition compact_filter {X} {T : Topology X} (k : compact_space T) : filter_compact T.
Proof.
  intro F. apply (dne (exists_merely (λ x ↦ filter_cluster T F x))). intro n.
  pose (J := ∑ U, is_open T U × belongs F (complement U)).
  pose (B := λ i : J ↦ i.1).
  assert (c : covers full B).
  { intros x _. apply (dne (indexed_union B x)). intro m. apply n. apply ptr. refine '(@Sig.pair _ _ x _).
    intros U u V v. apply (dne (meets U V)). intro d.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ u). intros [G [g [a t]]].
    assert (w : belongs F (complement G)).
    { refine '(Filter.upward F _ v). intros y b e. apply d. apply ptr. exact (@Sig.pair _ _ y (t y e,b)). }
    apply m. apply ptr. exact (@Sig.pair _ _ (G,(g,w)) a). }
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (k J B (λ i ↦ i.2.1) c)). intros [m s].
  assert (w : belongs F (complement (finite_join B m))).
  { clear s. rewrite (finite_join_complement B m). elim m using FiniteMeet_rect.
    - exact (Filter.whole F).
    - exact (λ i ↦ i.2.2).
    - intros i a j b. exact (Filter.inter F a b). }
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (Filter.proper F w)).
  intros [x b]. exact (b (s x One.pt)).
Defined.

Definition fip_filter {X J} (B : J → Subset X) (h : finite_intersection_property B) : Filter X :=
  generated_filter (finite_meet B) (ptr meet_unit) h
    (λ m n ↦ ptr (@Sig.pair _ (λ r ↦ HProp.carrier (finite_meet B r ⊆ finite_meet B m ∩ finite_meet B n))
      (meet_pair m n) (subset_refl _))).

Definition fip_member {X J} {B : J → Subset X} (h : finite_intersection_property B) (i : J) :
  belongs (fip_filter B h) (B i).
Proof. apply ptr. refine '(@Sig.pair _ _ (meet_generator i) _). exact (subset_refl _). Defined.

Definition filter_fip {X} {T : Topology X} (k : filter_compact T) {J} (B : J → Subset X)
  (b : ∏ i, closed T (B i)) (h : finite_intersection_property B) : inhabited (indexed_intersection B).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k (fip_filter B h))). intros [x c].
  apply ptr. refine '(@Sig.pair _ _ x _). intro i. apply (dne (B i x)). intro n.
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (c _ (open_neighborhood T (b i) n) _ (fip_member h i))).
  intros [y w]. exact (w.1 w.2).
Defined.

Definition fip_compact {X} {T : Topology X}
  (k : ∏ J (B : J → Subset X), (∏ i, closed T (B i)) → finite_intersection_property B →
    inhabited (indexed_intersection B)) : compact_space T.
Proof.
  intros J U o c. apply (dne (finite_subcover full U)). intro n.
  pose (B := λ j ↦ complement (U j)).
  assert (h : finite_intersection_property B).
  { intro m. apply (dne (inhabited (finite_meet B m))). intro z. apply n.
    apply ptr. refine '(@Sig.pair _ _ m _). intros x _. apply (dne (finite_join U m x)). intro d.
    apply z. apply ptr. exact (@Sig.pair _ _ x (mem_eq (finite_join_complement U m) x d)). }
  refine '(PropTrunc_rec (HProp.witness empty_prop) _ (k J B (λ i ↦ closed_complement T (o i)) h)).
  intros [x b]. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (c x One.pt)).
  intros [i a]. exact (b i a).
Defined.

Definition filter_to_compact {X} {T : Topology X} (k : filter_compact T) : compact_space T :=
  fip_compact (λ _ ↦ filter_fip k).

(** @math [7.4.110] Every ultrafilter on a compact space converges, with mere existence of a limit. *)
Definition compact_ultra {X} {T : Topology X} (k : compact_space T) : ultra_compact T.
Proof.
  intros F u. refine '(PropTrunc_rec prop_trunc_is_prop _ (compact_filter k F)). intros [x h].
  apply ptr. exact (@Sig.pair _ _ x (ultra_cluster_limit u h)).
Defined.

(** @math [7.4.120] Conversely, assume every filter admits an ultrafilter refinement. *)
Definition ultra_to_compact {X} {T : Topology X} (k : ultra_compact T)
  (z : ∏ F : Filter X, exists_merely (λ G ↦ finer F G × ultrafilter G)) : compact_space T.
Proof.
  apply filter_to_compact. intro F.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (z F)). intros [G [s u]].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k G u)). intros [x l].
  apply ptr. refine '(@Sig.pair _ _ x _). intros U a V b. exact (filter_limit_cluster l U a V (s V b)).
Defined.

Definition compact_net {X} {T : Topology X} (k : compact_space T) {J} (D : Direction J) (p : J → X) :
  exists_merely (λ x ↦ net_cluster T D p x).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (compact_filter k (tail_filter D p))). intros [x c].
  apply ptr. exact (@Sig.pair _ _ x ((net_cluster_filter T D p x).2 c)).
Defined.

Definition compact_of_net {X} (T : Topology X)
  (k : ∏ J (D : Direction J) (p : J → X), exists_merely (λ x ↦ net_cluster T D p x)) : compact_space T.
Proof.
  apply filter_to_compact. intro F.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (k _ (sample_direction F) (sampled F))). intros [x c].
  apply ptr. exact (@Sig.pair _ _ x ((sampled_cluster F T x).2 c)).
Defined.

(** No simultaneous choice of limits is required for Hausdorff
    factors. Each coordinate is determined by its image filter. *)
Definition ultra_product {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (s : ∏ j, is_set (Y j)) (h : ∏ j, hausdorff (S j))
  (k : ∏ j, ultra_compact (S j)) : ultra_compact (product_topology S).
Proof.
  intros F u. pose (π := λ j (y : ∏ i, Y i) ↦ y j).
  pose (l := λ j ↦ hausdorff_limit (s j) (h j) (map_filter (π j) F)
    (k j _ (map_ultra (π j) u))).
  apply ptr. refine '(@Sig.pair _ _ (λ j ↦ (l j).1) _).
  exact ((filter_product_limit S F _).2 (λ j ↦ (l j).2)).
Defined.

(** @math [7.4.30] Compact Hausdorff factors with set carriers. Supply ultrafilter extensions on the product. *)
Definition compact_product {J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (s : ∏ j, is_set (Y j)) (h : ∏ j, hausdorff (S j))
  (k : ∏ j, compact_space (S j))
  (extend : ∏ F : Filter (∏ j, Y j), exists_merely (λ G ↦ finer F G × ultrafilter G)) :
  compact_space (product_topology S) :=
  ultra_to_compact (ultra_product S s h (λ j ↦ compact_ultra (k j))) extend.
