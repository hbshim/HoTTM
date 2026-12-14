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
  (I : Interiors T) (U : Subset@{x p} X) : Subset@{x p} X := interior I U.

Example discrete_interior_computes {X} (A : Subset X) : interior (discrete_interiors X) A = A := refl _.
Example discrete_intersection_closure {X} (A : Subset X) (x : X) : in_closure (discrete X) A x ↔ A x :=
  (λ h ↦ h A One.pt (subset_refl A), λ a V _ s ↦ s x a).
Example discrete_negative_closure {X} (A : Subset X) (x : X) :
  closure (discrete_interiors X) A x ↔ (¬ ¬ A x) := (id _,id _).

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
  Let cylinders := Sig.Sig@{b} J (λ j ↦ Sig.Sig@{b} (Subset (Y j)) (λ V ↦ HProp.carrier (is_open (S j) V))).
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

