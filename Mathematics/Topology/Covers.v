(** * Covers and finite subfamilies *)
From HoTTM.Mathematics.Topology Require Export Regularity.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition covers {X J} (A : Subset X) (B : J → Subset X) := A ⊆ indexed_union B.
Definition cover {X J} (B : J → Subset X) := ∏ x, indexed_union B x.
Definition open_cover {X J} (T : Topology X) (B : J → Subset X) :=
  (∏ j, is_open T (B j)) × cover B.
Definition refines_cover {X I J} (B : I → Subset X) (C : J → Subset X) :=
  ∏ i, exists_merely (λ j ↦ B i ⊆ C j).

(** The expressions indexing finite meets also index finite joins. *)
Fixpoint finite_join {X J} (B : J → Subset X) (m : FiniteMeet J) : Subset X :=
  match m with
  | meet_unit => empty
  | meet_generator i => B i
  | meet_pair l r => finite_join B l ∪ finite_join B r
  end.

Definition finite_subcover {X J} (A : Subset X) (B : J → Subset X) :=
  exists_merely (λ m ↦ A ⊆ finite_join B m).
Definition finite_intersection_property {X J} (B : J → Subset X) :=
  ∏ m, inhabited (finite_meet B m).
Definition point_finite {X J} (B : J → Subset X) :=
  ∏ x, finite_subcover (λ j ↦ B j x) (λ i j ↦ merely (j = i)).
Definition locally_finite {X J} (T : Topology X) (B : J → Subset X) :=
  ∏ x, exists_merely (λ U ↦ neighborhood T x U ×
    finite_subcover (λ j ↦ meets U (B j)) (λ i j ↦ merely (j = i))).
Definition shrinking {X J} (T : Topology X) (B C : J → Subset X) :=
  open_cover T C × (∏ i, closure T (C i) ⊆ B i).

Definition finite_join_open {X J} {T : Topology X} {B : J → Subset X}
  (o : ∏ j, is_open T (B j)) (m : FiniteMeet J) : is_open T (finite_join B m).
Proof.
  elim m using FiniteMeet_rect.
  - exact (open_empty T).
  - exact o.
  - intros i p j q. exact (open_join T p q).
Defined.

Definition finite_join_map {X Y J} (f : X → Y) (B : J → Subset Y) (m : FiniteMeet J) :
  finite_join (λ j ↦ preimage f (B j)) m ⊆ preimage f (finite_join B m).
Proof.
  elim m using FiniteMeet_rect.
  - exact (λ _ ↦ initial_to _).
  - exact (λ _ ↦ subset_refl _).
  - intros i p j q x w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|b].
    + exact (ptr (Sum.inl (p x a))).
    + exact (ptr (Sum.inr (q x b))).
Defined.

Definition finite_join_complement {X J} (B : J → Subset X) (m : FiniteMeet J) :
  complement (finite_join B m) = finite_meet (λ j ↦ complement (B j)) m.
Proof.
  elim m using FiniteMeet_rect.
  - exact not_empty.
  - intro i. exact (refl _).
  - intros i p j q. simpl. rewrite (not_join _ _). rewrite p. rewrite q. exact (refl _).
Defined.

Definition finite_refinement {X I J} {B : I → Subset X} {C : J → Subset X}
  (r : refines_cover B C) (m : FiniteMeet I) :
  exists_merely (λ n ↦ finite_join B m ⊆ finite_join C n).
Proof.
  elim m using FiniteMeet_rect.
  - apply ptr. refine '(@Sig.pair _ _ meet_unit _). exact (λ _ ↦ initial_to _).
  - intro i. refine '(PropTrunc_rec prop_trunc_is_prop _ (r i)). intros [j s].
    apply ptr. exact (@Sig.pair _ _ (meet_generator j) s).
  - intros i p j q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [l s].
    refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [k t].
    apply ptr. refine '(@Sig.pair _ _ (meet_pair l k) _).
    intros x w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a|b].
    + exact (ptr (Sum.inl (s x a))).
    + exact (ptr (Sum.inr (t x b))).
Defined.

Definition finite_refinement_cover {X I J} {B : I → Subset X} {C : J → Subset X}
  (r : refines_cover B C) {A : Subset X} (h : finite_subcover A B) : finite_subcover A C.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [m s].
  refine '(PropTrunc_rec prop_trunc_is_prop _ (finite_refinement r m)). intros [n t].
  apply ptr. refine '(@Sig.pair _ _ n _). exact (λ x a ↦ t x (s x a)).
Defined.

Definition countably_covered {X J} (B : J → Subset X) :=
  exists_merely (λ P : Subset ℕ ↦ ∑ f : (∑ n, P n) → J, cover (B ∘ f)).
Definition lindelof {X} (T : Topology X) :=
  ∏ J (B : J → Subset X), open_cover T B → countably_covered B.
Definition second_countable {X} (T : Topology X) :=
  exists_merely (λ B : ℕ → Subset X ↦ is_basis T B).
Definition separable {X} (T : Topology X) :=
  exists_merely (λ P : Subset ℕ ↦ ∑ f : (∑ n, P n) → X, dense T (direct_image f full)).

Definition second_subspace {X} {T : Topology X} (h : second_countable T) (A : Subset X) :
  second_countable (subspace T A).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [B b].
  apply ptr. exact (@Sig.pair _ _ (λ i ↦ preimage Sig.pr1 (B i)) (relative_basis T A B b)).
Defined.

Definition second_open_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (h : second_countable T) (c : continuous T S f) (o : open_map T S f)
  (onto : surjective f) : second_countable S.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [B b].
  pose (D := λ i ↦ direct_image f (B i)). apply ptr. refine '(@Sig.pair _ _ D _). intro V. refine '(_, _).
  - intros v y a. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x e].
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((b _).1 (c V v) x
      (transport (λ z ↦ HProp.carrier (V z)) e⁻¹%_eq a))). intros [i [u s]].
    exact (basic_intro D i (ptr {| Fiber.point := (x,u); Fiber.eq := e |}) ((image_preimage f _ _).2 s)).
  - intro v. apply (open_local S). intros y a. refine '(PropTrunc_rec prop_trunc_is_prop _ (v y a)).
    intros [i [u s]]. exact (local_intro (o _ (basis_member_open b i)) u s).
Defined.

Definition lindelof_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (h : lindelof T) (c : continuous T S f) (onto : surjective f) : lindelof S.
Proof.
  intros J B [o v]. pose (D := λ j ↦ preimage f (B j)).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h J D ((λ j ↦ c _ (o j)),λ x ↦ v (f x)))).
  intros [P [g k]]. apply ptr. refine '(@Sig.pair _ _ P _). refine '(@Sig.pair _ _ g _).
  intro y. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x e].
  exact (transport (λ z ↦ HProp.carrier (indexed_union (B ∘ g) z)) e (k x)).
Defined.

Definition separable_image {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (h : separable T) (c : continuous T S f) (onto : surjective f) : separable S.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [P [g k]].
  apply ptr. refine '(@Sig.pair _ _ P _). refine '(@Sig.pair _ _ (f ∘ g) _).
  intro y. refine '(PropTrunc_rec (HProp.witness (closure S _ y)) _ (onto y)). intros [x e].
  refine '(transport (λ z ↦ HProp.carrier (closure S (direct_image (f ∘ g) full) z)) e _).
  intros V v t. apply (k x (preimage f V) (closed_preimages c V v)). intros z w.
  refine '(PropTrunc_rec (HProp.witness (V (f z))) _ w). intros [[i a] p].
  exact (transport (λ l ↦ HProp.carrier (V (f l))) p (t _ (image_intro (f ∘ g) full i One.pt))).
Defined.

(** The enumeration may include empty basic opens. A marked basis
    needs points only for those terms which are inhabited. *)
Definition second_separable {X} {T : Topology X} {B : ℕ → Subset X} (b : is_basis T B)
  (p : ∏ i : ∑ n, inhabited (B n), ∑ x, B i.1 x) : separable T.
Proof.
  pose (P := λ i ↦ inhabited (B i)).
  pose (g := λ i ↦ (p i).1).
  apply ptr. refine '(@Sig.pair _ _ P _). refine '(@Sig.pair _ _ g _). intro x.
  apply ((closure_meets T _ _).2). intros U u.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((basis_neighborhood b x U).1 u)). intros [i [a s]].
  assert (w : P i). { apply ptr. exact (@Sig.pair _ _ x a). }
  pose (j := @Sig.pair _ (λ n ↦ HProp.carrier (P n)) i w).
  apply ptr. exact (@Sig.pair _ _ (g j) (s _ (p j).2,image_intro g full j One.pt)).
Defined.

Definition second_lindelof {X} {T : Topology X} {B : ℕ → Subset X} (b : is_basis T B)
  (refine_basis : ∏ J (U : J → Subset X), open_cover T U →
    ∏ i : ∑ n, exists_merely (λ j ↦ B n ⊆ U j), ∑ j, B i.1 ⊆ U j) :
  lindelof T.
Proof.
  intros J U [o a].
  pose (P := λ n ↦ exists_merely (λ j ↦ B n ⊆ U j)).
  pose (p := refine_basis J U (o,a)).
  apply ptr. refine '(@Sig.pair _ _ P _). refine '(@Sig.pair _ _ (λ i ↦ (p i).1) _). intro x.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (a x)). intros [j t].
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((b _).1 (o j) x t)). intros [n [d s]].
  assert (w : P n). { apply ptr. exact (@Sig.pair _ _ j s). }
  pose (i := @Sig.pair _ (λ n ↦ HProp.carrier (P n)) n w).
  apply ptr. exact (@Sig.pair _ _ i ((p i).2 x d)).
Defined.
