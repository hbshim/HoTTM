(** Clients of the public topology interface. *)
From HoTTM.Mathematics Require Import GeneralTopology.
Local Open Scope subset_scope.

Definition subsets_on_large_carrier@{x p | p < x} (X : Type@{x}) := Subset@{x p} X.
Definition subsets_with_large_truth@{x p | x < p} (X : Type@{x}) := Subset@{x p} X.
Definition membership_pulls_back@{x y p |} {X : Type@{x}} {Y : Type@{y}}
  (f : X → Y) (A : Subset@{y p} Y) : Subset@{x p} X := preimage f A.

(* Operator laws allow membership strictly above Set. Arbitrary unions
   also allow the index type to live below the membership universe. *)
Section MembershipLevels.
  Universes i p.
  Constraint Set < p. Constraint i < p.
  Context {X : Type} (C : ClosureOperator X) (I : InteriorOperator X).
  Definition closure_membership (A : Subset@{_ p} X) : Subset@{_ p} X := cl_op C A.
  Definition interior_membership (A : Subset@{_ p} X) : Subset@{_ p} X := int_op I A.
  Definition small_index_union {J : Type@{i}} (T : Topology X) (F : J → Subset@{_ p} X)
    (o : ∏ j, is_open T (F j)) : is_open T (indexed_union F) := open_union T F o.
  Definition raised_inhabitation {J : Type@{i}} (T : Topology X) (x : X) (B : J → Subset X)
    (b : is_neighborhood_base T x B) : PropTrunc@{p p p p p p} J := local_base_inhabited b.
End MembershipLevels.

(** A neighborhood witness quantifies over the powerset at p. *)
Definition raw_neighborhood {X} (T : Topology X) (U : Subset X) := λ x ↦ neighborhood T x U.
Fail Definition raw_small_interior@{x p o +} (X : Type@{x}) (T : Topology@{x o p _ _ _ _ _ _ _ _ _ _ _} X)
  (U : Subset@{x p} X) : Subset@{x p} X := λ x ↦ neighborhood T x U.
Definition given_small_interior@{x p o +} (X : Type@{x}) (T : Topology@{x o p _ _ _ _ _ _ _ _ _ _ _} X)
  (I : InteriorOn T) (U : Subset@{x p} X) : Subset@{x p} X := small_interior I U.

Example discrete_interior_computes {X} (A : Subset X) : small_interior (discrete_interiors X) A = A := refl _.
Example discrete_intersection_closure {X} (A : Subset X) (x : X) : in_closure (discrete X) A x ↔ A x :=
  (λ h ↦ h A One.pt (subset_refl A), λ a V _ s ↦ s x a).
Example discrete_negative_closure {X} (A : Subset X) (x : X) :
  negative_closure (discrete_interiors X) A x ↔ (¬ ¬ A x) := (id _,id _).

Section Final.
  Context {X Y Z : Type} (T : Topology X) (S : Topology Z) (f : X → Y) (g : Y → Z).
  Example final_forward_computes (c : continuous (final_topology T f) S g) :
    (final_universal T S f g).1 c = c := refl _.
  Example final_backward_computes (c : continuous T S (g ∘ f)) :
    (final_universal T S f g).2 c = c := refl _.
End Final.

Section Products.
  Context {J : Type} {Y : J → Type} (S : ∏ j, Topology (Y j)) {X : Type} (f : ∏ j, X → Y j).
  Example evaluation_computes (x : X) (j : J) : evaluation f x j = f j x := refl _.
  Example meet_unit_computes (B : J → Subset X) : finite_meet B meet_unit = full := refl _.
  Example meet_generator_computes (B : J → Subset X) (j : J) : finite_meet B (meet_generator j) = B j := refl _.
  Example meet_pair_computes (B : J → Subset X) (m n : FiniteMeet J) :
    finite_meet B (meet_pair m n) = finite_meet B m ∩ finite_meet B n := refl _.
End Products.

(** The index of a basic open can be smaller than the witnesses for openness
    in the product. Fix the two levels in the target of the projection. *)
Section ProductWitnessLevels.
  Universes b o. Constraint b < o.
  Context {J : Type} {Y : J → Type} (S : ∏ j, Topology (Y j)).
  Let P := ∏ i, Y i.
  Let cylinders := Sig@{b} J (λ j ↦ Sig@{b} (Subset (Y j)) (λ V ↦ HProp.carrier (is_open (S j) V))).
  Let subbasis : cylinders → Subset P := initial_subbasis S (λ j (z : P) ↦ z j).
  Let T : Topology@{_ o _ _ _ _ _ _ _ _ _ _ _ _} P := generated_topology subbasis.
  Local Notation OpenProjection j := (open_map T (S j) (λ z : P ↦ z j)).
  Definition projection_separated j (sj : is_set J) (dec : ∏ i, (j = i) + ((j = i) → 0)) :
    OpenProjection j := projection_open S j sj dec.
  Definition classical_projection_separated (sj : is_set J) j :
    OpenProjection j := projection_open_classical S sj j.
End ProductWitnessLevels.

Section Quotients.
  Context {X Y : Type} (sy : is_set Y) (f : X → Y) (onto : surjective f).
  Example fiber_equivalence_computes (x : X) :
    fiber_decomposition_equiv sy f onto (quot x) = f x := refl _.
  Example fiber_projection_computes (x : X) : decomposition_map (fiber_decomposition sy f onto) x = f x := refl _.
End Quotients.

(** The openness witness can live above the surjectivity witness in the
    open-map criterion. In the closed case the topology witness can be smaller. *)
Section OpenSurjection.
  Universes t o. Constraint t < o.
  Context {X Y : Type} {T : Topology@{_ _ _ o _ _ _ _ _ _ _ _ _ _} X} {S : Topology Y}
    {f : X → Y} (onto : surjective@{_ _ _ _ _ _ _ t} f) (c : continuous T S f).
  Definition open_surjection_separated (h : open_map T S f) : is_quotient_map T S f :=
    open_surjection_quotient onto c h.
End OpenSurjection.

Section ClosedSurjection.
  Universes t o. Constraint o < t.
  Context {X Y : Type} {T : Topology@{_ _ _ _ _ _ _ _ _ _ _ _ o _} X} {S : Topology Y}
    {f : X → Y} (onto : surjective@{_ _ _ _ _ _ _ t} f) (c : continuous T S f).
  Definition closed_surjection_separated (h : closed_map T S f) : is_quotient_map T S f :=
    closed_surjection_quotient onto c h.
End ClosedSurjection.

Section Attaching.
  Context {X Y : Type} (A : Subset X) (f : (∑ x, A x) → Y) (U : Subset X) (V : Subset Y)
    (h : ∏ a : ∑ x, A x, U a.1 ↔ V (f a)).
  Example attached_left_computes (x : X) : attached_subset A f U V h (Attaching.inl A f x) = U x := refl _.
  Example attached_right_computes (y : Y) : attached_subset A f U V h (Attaching.inr A f y) = V y := refl _.
End Attaching.


Section PredicateComputation.
  Context {X : Type} (T : Topology X) (A : Subset X) (x : X).

  Example interior_computes : interior T A x = neighborhood T x A := refl _.
  Example closure_computes : closure T A x = in_closure T A x := refl _.
  Example interior_twice : interior T (interior T A) = interior T A := interior_idempotent T A.
  Example closure_twice : closure T (closure T A) = closure T A := closure_idempotent T A.
  Example neighborhood_computes : belongs (neighborhood_filter T x) A = neighborhood T x A := refl _.
  Example identity_computes : homeo_equiv (homeomorphism_id T) x = x := refl _.
End PredicateComputation.

Section NamedMaps.
  Context {X Y Z : TopologicalSpace}
    (f : continuous_maps X Y) (g : continuous_maps Y Z) (x : TopologicalSpace.carrier X).
  Example composition_on_points :
    ContinuousMap.map (Category.compose topological_spaces g f) x = g (f x) := refl _.
  Example underlying_named_map :
    QuiverMorphism.map1 underlying_set_functor f x = f x := refl _.
  Example identity_of_spaces (h : Homeomorphism (topology X) (topology Y)) :
    X = Y := homeomorphism_space_eq h.
  Example iso_forward (h : Homeomorphism (topology X) (topology Y)) :
    ContinuousMap.map (Isomorphism.map (homeomorphism_isomorphism h)) x = homeo_equiv h x :=
    refl _.
  Example iso_round_trip (h : Homeomorphism (topology X) (topology Y)) :
    homeo_equiv (isomorphism_homeomorphism (homeomorphism_isomorphism h)) x = homeo_equiv h x :=
    refl _.
End NamedMaps.

Example parent_carrier (K : CompactHausdorffSpace) :
  TopologicalSpace.carrier (forget_compact K) = CompactHausdorffSpace.carrier K := refl _.

Section ConvergenceComputation.
  Context {X J : Type} (p : J → X) (A : Subset X) (D : Direction J).
  Example tail_computes : belongs (tail_filter D p) A = eventually D p A := refl _.
  Example filter_image_computes (F : Filter J) :
    belongs (map_filter p F) A = belongs F (preimage p A) := refl _.
  Example ball_computes (E : Subset (X × X)) (x y : X) : ball E x y = E (x,y) := refl _.
End ConvergenceComputation.

Section CompactClients.
  Context {X : Type} {T : Topology X}.
  Example clopen_basis (k : compact_space T) (h : hausdorff T)
    (t : totally_disconnected T) : zero_dimensional T :=
    compact_zero_dimensional k h t.
  Example finite_components (s : is_set X) (k : compact_space T) (l : locally_connected T) :
    finite_subcover full (component_set T full) :=
    finitely_many_components s k l.
  Example second_category_test (h : second_category T)
    (F : ℕ → Subset X) (o : ∏ n, is_open T (F n)) (d : ∏ n, dense T (F n)) :
    inhabited (indexed_intersection F) := (second_category_iff T).1 h F o d.
End CompactClients.

Section MetricClients.
  Universes u v. Constraint Set < u. Constraint u < v.
  Context {X : Type@{u}} {Y : Type@{v}} (d : Metric X) (e : Pseudometric Y)
    (f : X → Y) (x y : X) (r : Radius).

  Example metric_parent : distance d x y = Metric.distance d x y := refl _.
  Example metric_ball_test : metric_ball d x r y = (distance d x y < r.1)%metric := refl _.
  Example metric_uniform_test : metric_topology d = uniform_topology (metric_uniformity d) :=
    metric_uniform_topology d.
  Example metric_set : is_set X := metric_carrier_set d.
  Example metric_basis : first_countable (metric_topology d) := metric_first_countable d.

  Example metric_modulus_test (m : uniform_modulus d e f) :
    (compose_moduli (identity_modulus d) m).1 r = m.1 r := refl _.
  Example metric_rate_test (p : ℕ → X) (a : metric_rate d p x) :
    sequence_limit (metric_topology d) p x := sequence_limit_with_rate a.
  Example metric_threshold (p : ℕ → X) (a : metric_rate d p x) (m : modulus_at d e f x) :
    (map_metric_rate m a).1 r = a.1 (m.1 r) := refl _.
  Example metric_map (c : ∏ z, metric_continuous_at d e f z) :
    continuous (metric_topology d) (metric_topology e) f := (metric_continuity d e f).2 c.
  Example metric_subtype (A : Subset X) (z w : ∑ a, A a) :
    distance (subspace_metric d A) z w = distance d z.1 w.1 := refl _.
End MetricClients.

Example ordinary_real_distance (x y : Dedekind.Real.Real) :
  distance real_metric x y = real_distance x y := refl _.
Example complete_real_line : metric_complete real_metric := real_metric_complete.
From HoTTM.Mathematics.Analysis Require Import Completeness.
Example unchanged_threshold (p : ℕ → Dedekind.Real.Real) (c : RealLimits.cauchy p)
  (e : RationalScale.E) (n i : ℕ) (t : RealLimits.tail p e n) (h : nat_le n i) :
  (real_distance (p i) (RealLimits.limit p c) ≤ (error_radius e).1)%metric :=
  real_metric_error p c t i h.
