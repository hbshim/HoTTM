(** * Maps and descent for quiver realizations *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/GraphQuotient.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import IdentityFamilies.
From HoTTM.Mathematics Require UnivalentFamilies.

Prod Inductive QuiverDescent {A : Type} {R : EndoRelation A} :=
  vertex_family : A → Type;
  edge_equiv : ∏ a b (r : R a b), vertex_family a ≃ vertex_family b.
Export QuiverDescent (QuiverDescent(..), vertex_family_pred).
Notation vertex_family := QuiverDescent.vertex_family (only parsing).
Notation edge_equiv := QuiverDescent.edge_equiv (only parsing).

Definition realize_family {A : Type} {R : A → A → Type} (d : @QuiverDescent A R) : FreeEqualityGroupoidRel A R → Type :=
  @FreeEqualityGroupoidRel_rec A R Type (vertex_family d) (λ r ↦ ua (edge_equiv d (EndoRelatedPair.dom r) (EndoRelatedPair.cod r) (EndoRelatedPair.witness r))).

Definition restrict_family {A : Type} {R : A → A → Type} (P : FreeEqualityGroupoidRel A R → Type) : @QuiverDescent A R :=
  QuiverDescent.literal {| vertex_family := λ a ↦ P (@FreeEqualityGroupoidRel.obj A R a);
     edge_equiv := λ a b r ↦ EquivalenceAlgebra.transport_equiv P (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})) |}.

(** Keep the universe of the recursor family independent of the one used to
    apply the edge equivalence. Each factor can be instantiated separately. *)
Definition transport_edge@{o a f h +} {A : Type@{o}} {R : EndoRelation@{o a} A}
  (d : @QuiverDescent@{o a f} A R) (r : EndoRelatedPair@{h h} R) (v : vertex_family d (EndoRelatedPair.dom r)) :
  transport (realize_family d) (FreeEqualityGroupoidRel.mor r) v =
  edge_equiv d (EndoRelatedPair.dom r) (EndoRelatedPair.cod r) (EndoRelatedPair.witness r) v :=
  (transport_compose (λ T : Type ↦ T) (realize_family d) (FreeEqualityGroupoidRel.mor r) v ·
   ap (λ p ↦ transport (λ T : Type ↦ T) p v)
     (@FreeEqualityGroupoidRel_comp1 A R Type (vertex_family d)
       (λ w ↦ ua (edge_equiv d (EndoRelatedPair.dom w) (EndoRelatedPair.cod w) (EndoRelatedPair.witness w))) r) ·
   UnivalentFamilies.transport_ua (edge_equiv d (EndoRelatedPair.dom r) (EndoRelatedPair.cod r) (EndoRelatedPair.witness r)) v)%_eq.

Prod Inductive QuiverDescentSection {A : Type} {R : EndoRelation A} (d : @QuiverDescent A R) :=
  vertex_section : ∏ x, vertex_family d x;
  section_edge : ∏ a b (r : R a b), edge_equiv d a b r (vertex_section a) = vertex_section b.
Export QuiverDescentSection (QuiverDescentSection(..), vertex_section_pred).
Notation vertex_section := QuiverDescentSection.vertex_section (only parsing).
Notation section_edge := QuiverDescentSection.section_edge (only parsing).

Definition realize_section {A : Type} {R : A → A → Type} {d : @QuiverDescent A R} (s : @QuiverDescentSection A R d) : ∏ z, realize_family d z :=
  @FreeEqualityGroupoidRel_rect A R (realize_family d) (vertex_section s) (λ w ↦ (transport_edge d w _ · section_edge s (EndoRelatedPair.dom w) (EndoRelatedPair.cod w) (EndoRelatedPair.witness w))%_eq).

Definition realize_section_edge {A : Type} {R : A → A → Type} {d : @QuiverDescent A R} (s : @QuiverDescentSection A R d) a b (r : R a b) :
  apd (realize_section s) (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})) = (transport_edge d (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |}) _ · section_edge s a b r)%_eq :=
  @FreeEqualityGroupoidRel_compt1 A R (realize_family d) (vertex_section s) (λ w ↦ (transport_edge d w _ · section_edge s (EndoRelatedPair.dom w) (EndoRelatedPair.cod w) (EndoRelatedPair.witness w))%_eq) (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |}).

Definition total_vertex {A : Type} {R : A → A → Type} (d : @QuiverDescent A R) (a : A) (x : vertex_family d a) : ∑ z, realize_family d z := (@FreeEqualityGroupoidRel.obj A R a,x).

Definition total_edge {A : Type} {R : A → A → Type} (d : @QuiverDescent A R) a b (r : R a b) (x : vertex_family d a) (y : vertex_family d b)
  (q : edge_equiv d a b r x=y) : total_vertex d a x=total_vertex d b y :=
  Sig.eq_of_lift (P:=realize_family d) (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})) (transport_edge d (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |}) x · q)%_eq.

Definition realization_map {A B} (f : A → B) {R : A → A → Type} {S : B → B → Type}
  (d : ∏ a b, R a b → S (f a) (f b)) : FreeEqualityGroupoidRel A R → FreeEqualityGroupoidRel B S :=
  FreeEqualityGroupoidRel_rec _ (λ a ↦ @FreeEqualityGroupoidRel.obj B S (f a)) (λ w ↦ FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ S
    {| dom := (f (EndoRelatedPair.dom w));
       cod := (f (EndoRelatedPair.cod w));
       witness := (d (EndoRelatedPair.dom w) (EndoRelatedPair.cod w) (EndoRelatedPair.witness w)) |})).

Definition realization_map_edge {A B} (f : A → B) {R : A → A → Type} {S : B → B → Type}
  (d : ∏ a b, R a b → S (f a) (f b)) a b (r : R a b) :
  ap (realization_map f d) (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})) =
    FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ S {| dom := (f a); cod := (f b); witness := (d a b r) |}) :=
  @FreeEqualityGroupoidRel_comp1 A R _ _ _ (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |}).

Definition realization_map_id {A} (R : A → A → Type) : realization_map (id A) (λ a b ↦ id (R a b)) ∼ id _.
Proof.
  unfold pointwise_equality. refine '(FreeEqualityGroupoidRel_rect (λ z ↦ _ = _) (λ _ ↦ refl _) _). intros [a b r].
  apply (Equiv.map (lift_eq_between_maps_boundary (f:=realization_map (id A) (λ a b ↦ id (R a b)))
    (g:=id (FreeEqualityGroupoidRel A R)) _ _ _)).
  exact (Eq.unit _ · ap_id _ · (realization_map_edge (id A) (λ a b ↦ id (R a b)) _ _ r)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition realization_map_compose {A B C} {R : A → A → Type} {S : B → B → Type} {T : C → C → Type}
  (f : A → B) (d : ∏ a b, R a b → S (f a) (f b)) (g : B → C) (k : ∏ a b, S a b → T (g a) (g b)) :
  realization_map (g ∘ f) (λ a b ↦ k _ _ ∘ d a b) ∼ realization_map g k ∘ realization_map f d.
Proof.
  unfold pointwise_equality. refine '(FreeEqualityGroupoidRel_rect (λ z ↦ _ = _) (λ _ ↦ refl _) _). intros [a b r].
  apply (Equiv.map (lift_eq_between_maps_boundary (f:=realization_map (g ∘ f) (λ a b ↦ k _ _ ∘ d a b))
    (g:=realization_map g k ∘ realization_map f d) _ _ _)).
  exact (Eq.unit _ · ap_compose (realization_map f d) (realization_map g k) _ ·
    ap (ap (realization_map g k)) (realization_map_edge f d _ _ r) ·
    realization_map_edge g k _ _ (d a b r) ·
    (realization_map_edge (g ∘ f) (λ a b ↦ k _ _ ∘ d a b) _ _ r)⁻¹ · Eq.counit _)%_eq.
Defined.
