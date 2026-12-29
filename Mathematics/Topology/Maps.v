(** * Continuous maps and induced topologies *)
From HoTTM.Mathematics.Topology Require Export Interior Bases.
From HoTTM.Mathematics Require Import MapRelations.
Local Open Scope subset_scope.

Definition continuous {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  ∏ V, is_open S V → is_open T (preimage f V).

Definition continuous_at {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X) :=
  ∏ V, neighborhood S (f x) V → neighborhood T x (preimage f V).

(** @math [7.2.10] Continuity can be checked pointwise. *)
Definition continuity_at_points {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :
  continuous T S f ↔ (∏ x, continuous_at T S f x).
Proof.
  refine '(_, _).
  - intros c x V n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [G [g [a s]]].
    exact (local_intro (U := preimage f V) (c G g) a (λ y ↦ s (f y))).
  - intros c V o. apply (open_local T). intros x a. exact (c x V (open_neighborhood S o a)).
Defined.

Definition continuous_at_iff_images {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X) :
  continuous_at T S f x ↔ (∏ V, neighborhood S (f x) V →
    PropTrunc (∑ U : Subset X, neighborhood T x U × (direct_image f U ⊆ V))).
Proof.
  refine '(_, _).
  - intros c V v. apply ptr. refine '(@Sig.pair _ _ (preimage f V) _).
    exact (c V v,(image_preimage f _ _).2 (subset_refl _)).
  - intros h V v. refine '(PropTrunc_rec prop_trunc_is_prop _ (h V v)). intros [U [u s]].
    exact (neighborhood_upward ((image_preimage f U V).1 s) u).
Defined.

Definition cocontinuous_at {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) (x : X) :=
  ∏ U, neighborhood T x U → PropTrunc (∑ V : Subset Y, neighborhood S (f x) V × (preimage f V ⊆ U)).

Definition cocontinuous_reflects_open {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (onto : surjective f) (co : ∏ x, cocontinuous_at T S f x) (U : Subset Y)
  (o : is_open T (preimage f U)) : is_open S U.
Proof.
  apply (open_local S). intros y a. refine '(PropTrunc_rec prop_trunc_is_prop _ (onto y)). intros [x p].
  refine '(transport (λ t ↦ HProp.carrier (neighborhood S t U)) p _).
  refine '(PropTrunc_rec prop_trunc_is_prop _ (co x _ (open_neighborhood T o
    (transport (λ t ↦ HProp.carrier (U t)) p⁻¹%_eq a)))). intros [V [v s]].
  refine '(neighborhood_upward (U := V) (V := U) _ v). intros z b.
  refine '(PropTrunc_rec (HProp.witness (U z)) _ (onto z)). intros [w e].
  exact (transport (λ t ↦ HProp.carrier (U t)) e (s w (transport (λ t ↦ HProp.carrier (V t)) e⁻¹%_eq b))).
Defined.

Definition reflect_open_cocontinuous {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (inj : injective f) (reflects : ∏ V, is_open T (preimage f V) → is_open S V) (x : X) :
  cocontinuous_at T S f x.
Proof.
  intros U n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [G [g [a s]]].
  assert (p : preimage f (direct_image f G) = G).
  { apply subset_ext.
    - intros y w. refine '(PropTrunc_rec (HProp.witness (G y)) _ w). intros [[z b] e].
      exact (transport (λ t ↦ HProp.carrier (G t)) (inj z y e) b).
    - exact (image_intro f G). }
  apply ptr. refine '(@Sig.pair _ _ (direct_image f G) _). refine '(_, _).
  - exact (open_neighborhood S (reflects _ (transport (λ V ↦ HProp.carrier (is_open T V)) p⁻¹%_eq g))
      (image_intro f G x a)).
  - intros y w. exact (s y (transport (λ V ↦ HProp.carrier (V y)) p w)).
Defined.

Definition continuous_id {X} (T : Topology X) : continuous T T (id X) := λ _ o ↦ o.
Definition continuous_compose {X Y Z} {T : Topology X} {S : Topology Y} {R : Topology Z}
  {f : X → Y} {g : Y → Z} (c : continuous T S f) (k : continuous S R g) :
  continuous T R (g ∘ f) := λ V v ↦ c (preimage g V) (k V v).

Definition continuous_of_pt_eq {X Y} {T : Topology X} {S : Topology Y} {f g : X → Y}
  (h : f ∼ g) (c : continuous T S f) : continuous T S g :=
  transport (continuous T S) (funext_equiv _ _ h) c.

Definition continuous_constant {X Y} (T : Topology X) (S : Topology Y) (y : Y) :
  continuous T S (λ _ ↦ y) :=
  λ V _ ↦ open_local T (λ _ ↦ V y) (λ x a ↦ local_intro (U := λ _ ↦ V y)
    (open_full T) One.pt (λ _ _ ↦ a)).

Definition closed_preimages {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (V : Subset Y) (v : closed S V) : closed T (preimage f V) :=
  c (complement V) v.

Definition continuous_of_closed_preimages {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (c : ∏ V, closed S V → closed T (preimage f V)) : continuous T S f.
Proof.
  intros U o. exact (transport (λ V ↦ HProp.carrier (is_open T (preimage f V)))
    (complement_involution U) (c _ (closed_complement S o))).
Defined.

Definition open_map {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  ∏ U, is_open T U → is_open S (direct_image f U).
Definition closed_map {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  ∏ V, closed T V → closed S (direct_image f V).

Local Unset Polymorphic Inductive Cumulativity.
(** @math [7.2.60] An equivalence of carriers continuous in both directions. *)
Prod Inductive Homeomorphism {X Y : Type} (T : Topology X) (S : Topology Y) :=
  homeo_equiv : X ≃ Y;
  homeo_continuous : continuous T S (Equiv.map homeo_equiv);
  homeo_inverse_continuous : continuous S T (Equiv.inverse homeo_equiv).
Export Homeomorphism (Homeomorphism(..), homeo_equiv_pred, homeo_continuous_pred).
Notation homeo_equiv := Homeomorphism.homeo_equiv (only parsing).
Notation homeo_continuous := Homeomorphism.homeo_continuous (only parsing).
Notation homeo_inverse_continuous := Homeomorphism.homeo_inverse_continuous (only parsing).
Arguments homeo_equiv {X Y T S} _.
Arguments homeo_continuous {X Y T S} _ _ _.
Arguments homeo_inverse_continuous {X Y T S} _ _ _.
Local Set Polymorphic Inductive Cumulativity.

(** Final topology on the codomain of a map. Surjectivity enters in the
    definition of a quotient map. *)
Definition final_topology {X Y} (T : Topology X) (f : X → Y) : Topology Y.
Proof.
  refine 'Topology.literal {| is_open := λ V ↦ is_open T (preimage f V); open_full := open_full T;
    open_meet := λ U V u v ↦ open_meet T u v; open_local := _ |}.
  intros U h. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (h (f x) a)). intros [V [v [b s]]].
  exact (local_intro (U := preimage f U) v b (λ y ↦ s (f y))).
Defined.

Definition final_continuous {X Y} (T : Topology X) (f : X → Y) :
  continuous T (final_topology T f) f := λ _ o ↦ o.

Definition final_universal {X Y Z} (T : Topology X) (R : Topology Z) (f : X → Y) (g : Y → Z) :
  continuous (final_topology T f) R g ↔ continuous T R (g ∘ f) := (id _,id _).

Definition continuous_generated {X Y J} (T : Topology X) (S : J → Subset Y) (f : X → Y) :
  continuous T (generated_topology S) f ↔ (∏ j, is_open T (preimage f (S j))) :=
  (λ c j ↦ c (S j) (generator_open S j), generated_least (final_topology T f) S).

(** Testing a map on a basis. *)
Definition continuous_on_basis {X Y J} (T : Topology X) {S : Topology Y} {B : J → Subset Y}
  (base : is_basis S B) (f : X → Y) : continuous T S f ↔ (∏ i, is_open T (preimage f (B i))).
Proof.
  refine '((λ (c : continuous T S f) i ↦ c _ (basis_member_open base i)), _).
  intros h U u. apply (open_local T). intros x a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((base U).1 u (f x) a)). intros [i [b s]].
  exact (local_intro (U := preimage f U) (h i) b (λ z ↦ s (f z))).
Defined.

Definition open_on_basis {X Y J} {T : Topology X} (S : Topology Y) {B : J → Subset X}
  (base : is_basis T B) (f : X → Y) : open_map T S f ↔ (∏ i, is_open S (direct_image f (B i))).
Proof.
  refine '((λ (o : open_map T S f) i ↦ o _ (basis_member_open base i)), _).
  intros h U u. apply (open_local S). intros y w.
  refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [[x a] p].
  refine '(transport (λ t ↦ HProp.carrier (neighborhood S t (direct_image f U))) p _).
  refine '(PropTrunc_rec prop_trunc_is_prop _ ((base U).1 u x a)). intros [i [b s]].
  exact (local_intro (h i) (image_intro f (B i) x b)
    ((image_preimage f (B i) (direct_image f U)).2 (λ z v ↦ image_intro f U z (s z v)))).
Defined.

Definition trace_basis {X Y} (S : Topology Y) (f : X → Y)
  (j : ∑ V : Subset Y, is_open S V) : Subset X := preimage f j.1.

Definition induced_topology {X Y} (S : Topology Y) (f : X → Y) : Topology X.
Proof.
  apply (basis_topology (trace_basis S f)).
  - intro x. apply ptr.
    refine '(@Sig.pair _ _ (@Sig.pair _ (λ V ↦ HProp.carrier (is_open S V)) full (open_full S)) One.pt).
  - intros [U u] [V v] x a b.
    refine '(basic_intro (trace_basis S f) (@Sig.pair _ _ (U ∩ V) (open_meet S u v))
      (a,b) (λ _ z ↦ z)).
Defined.

Definition induced_continuous {X Y} (S : Topology Y) (f : X → Y) : continuous (induced_topology S f) S f :=
  λ V v ↦ member_basic_open (trace_basis S f) (@Sig.pair _ _ V v).

Definition induced_universal {W X Y} (R : Topology W) (S : Topology Y) (f : X → Y) (g : W → X) :
  continuous R (induced_topology S f) g ↔ continuous R S (f ∘ g).
Proof.
  refine '((λ c ↦ continuous_compose c (induced_continuous S f)), _).
  intros c U o. apply (open_local R). intros w a.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (o (g w) a)). intros [[V v] [b t]].
  exact (local_intro (U := preimage g U) (c V v) b (λ z ↦ t (g z))).
Defined.

Definition subspace {X} (T : Topology X) (A : Subset X) :=
  induced_topology T (@Sig.pr1 X (λ x ↦ HProp.carrier (A x))).

Definition continuous_restriction {X Y} {T : Topology X} {S : Topology Y} {f : X → Y}
  (c : continuous T S f) (A : Subset X) : continuous (subspace T A) S (λ z ↦ f z.1) :=
  continuous_compose (induced_continuous T _) c.

Definition embedding {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :=
  injective f × (coarser T (induced_topology S f) × continuous T S f).

Definition initial_subbasis {X J} {Y : J → Type} (S : ∏ j, Topology (Y j)) (f : ∏ j, X → Y j)
  (a : ∑ j, ∑ V : Subset (Y j), is_open (S j) V) : Subset X := preimage (f a.1) a.2.1.

Definition initial_topology {X J} {Y : J → Type} (S : ∏ j, Topology (Y j)) (f : ∏ j, X → Y j) :=
  generated_topology (initial_subbasis S f).

Definition initial_maps_continuous {X J} {Y : J → Type} (S : ∏ j, Topology (Y j))
  (f : ∏ j, X → Y j) (j : J) : continuous (initial_topology S f) (S j) (f j) :=
  λ V o ↦ generator_open (initial_subbasis S f) (@Sig.pair _ _ j (@Sig.pair _ _ V o)).

Definition initial_universal {W X J} {Y : J → Type} (R : Topology W) (S : ∏ j, Topology (Y j))
  (f : ∏ j, X → Y j) (g : W → X) :
  continuous R (initial_topology S f) g ↔ (∏ j, continuous R (S j) (f j ∘ g)).
Proof.
  refine '((λ c j ↦ continuous_compose c (initial_maps_continuous S f j)), _).
  intro c. apply ((continuous_generated R (initial_subbasis S f) g).2).
  intros [j [V o]]. exact (c j V o).
Defined.

Definition initial_weakest {X J} {Y : J → Type} (T : Topology X) (S : ∏ j, Topology (Y j))
  (f : ∏ j, X → Y j) (c : ∏ j, continuous T (S j) (f j)) : coarser (initial_topology S f) T :=
  (initial_universal T S f (id X)).2 c.

Definition product_topology {J} {Y : J → Type} (S : ∏ j, Topology (Y j)) :=
  initial_topology S (λ j (y : ∏ i, Y i) ↦ y j).

Definition product_universal {W J} {Y : J → Type} (R : Topology W) (S : ∏ j, Topology (Y j))
  (g : W → ∏ j, Y j) :
  continuous R (product_topology S) g ↔ (∏ j, continuous R (S j) (λ w ↦ g w j)) :=
  initial_universal R S _ g.

