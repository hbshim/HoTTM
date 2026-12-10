(** Clients of the public topology interface. *)
From HoTTM.Mathematics Require Import GeneralTopology.
Local Set Universe Minimization ToSet.
Local Open Scope subset_scope.

Definition subsets_on_large_carrier@{x p | p < x} (X : Type@{x}) := Subset@{x p} X.
Definition subsets_with_large_truth@{x p | x < p} (X : Type@{x}) := Subset@{x p} X.
Definition membership_pulls_back@{x y p |} {X : Type@{x}} {Y : Type@{y}}
  (f : X → Y) (A : Subset@{y p} Y) : Subset@{x p} X := preimage f A.

(** A neighborhood witness quantifies over the powerset at p. *)
Definition raw_neighborhood {X} (T : Topology X) (U : Subset X) := λ x ↦ neighborhood T x U.
Fail Definition raw_small_interior@{x p o +} (X : Type@{x}) (T : Topology@{x o p _ _ _ _ _ _ _} X)
  (U : Subset@{x p} X) : Subset@{x p} X := λ x ↦ neighborhood T x U.
Definition given_small_interior@{x p o +} (X : Type@{x}) (T : Topology@{x o p _ _ _ _ _ _ _} X)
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

Section Quotients.
  Context {X Y : Type} (sy : isSet Y) (f : X → Y) (onto : surjective f).
  Example fiber_equivalence_computes (x : X) :
    fiber_decomposition_equiv sy f onto (quot x) = f x := refl _.
  Example fiber_projection_computes (x : X) : decomposition_map (fiber_decomposition sy f onto) x = f x := refl _.
End Quotients.

Section Attaching.
  Context {X Y : Type} (A : Subset X) (f : (∑ x, A x) → Y) (U : Subset X) (V : Subset Y)
    (h : ∏ a : ∑ x, A x, U a.1 ↔ V (f a)).
  Example attached_left_computes (x : X) : attached_subset A f U V h (attach_left A f x) = U x := refl _.
  Example attached_right_computes (y : Y) : attached_subset A f U V h (attach_right A f y) = V y := refl _.
End Attaching.

