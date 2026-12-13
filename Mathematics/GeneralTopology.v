(** * General topology on sets
    Experimental development. This file collects the constructions currently available. *)
From HoTTM.Mathematics.Topology Require Export ProductBases ProjectionExample Attaching.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.

Definition discrete_space (X : Type) (s : isSet X) : TopologicalSpace :=
  {| points := X; points_set := s; topology := discrete X |}.

Definition indiscrete_space (X : Type) (s : isSet X) : TopologicalSpace :=
  {| points := X; points_set := s; topology := indiscrete X |}.

Definition subspace_of (X : TopologicalSpace) (A : Subset (points X)) : TopologicalSpace :=
  {| points := ∑ x, A x; points_set := subset_points_set (points_set X) A;
     topology := subspace (topology X) A |}.

Definition product_space {J} (X : J → TopologicalSpace) : TopologicalSpace :=
  {| points := ∏ j, points (X j); points_set := forall_is_set (λ j ↦ points_set (X j));
     topology := product_topology (λ j ↦ topology (X j)) |}.

Definition sum_space {J} (s : isSet J) (X : J → TopologicalSpace) : TopologicalSpace :=
  {| points := ∑ j, points (X j); points_set := sigma_is_set s (λ j ↦ points_set (X j));
     topology := sum_topology (λ j ↦ topology (X j)) |}.

Definition identification_space (X : TopologicalSpace) (R : points X → points X → Type) : TopologicalSpace :=
  {| points := SetQuotient R; points_set := quotient_isSet R; topology := identification_topology (topology X) R |}.

Definition attached_space (X Y : TopologicalSpace) (A : Subset (points X)) (f : (∑ x, A x) → points Y) :
  TopologicalSpace :=
  {| points := attaching_space A f; points_set := quotient_isSet (attaching_relation f);
     topology := attaching_topology (topology X) (topology Y) A f |}.

