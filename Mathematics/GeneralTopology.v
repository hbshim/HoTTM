(** * General topology on sets
    Experimental development. This file collects the constructions currently available. *)
From HoTTM.Mathematics.Topology Require Export ProductBases ProjectionExample Attaching
  Baire ClopenBases Completeness BundledSpaces FunctionCompactness CompactProximity
  MetricSequences MetricSubspaces RealMetricLimits.
From HoTTM.Mathematics.CategoryTheory Require Export TopologicalLimits.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.

(** The carrier constructions are the ordinary dependent sum, product
    and set quotient. Only their topology is supplied here. *)
Definition subspace_of (X : TopologicalSpace) (A : Subset (TopologicalSpace.carrier X)) :=
  space_at (subset_points_set (TopologicalSpace.carrier_set X) A) (subspace (topology X) A).

Definition product_space {J} (X : J → TopologicalSpace) :=
  space_at (forall_is_set (λ j ↦ TopologicalSpace.carrier_set (X j)))
    (product_topology (λ j ↦ topology (X j))).

Definition sum_space {J} (s : is_set J) (X : J → TopologicalSpace) :=
  space_at (sigma_is_set s (λ j ↦ TopologicalSpace.carrier_set (X j)))
    (sum_topology (λ j ↦ topology (X j))).

Definition identification_space (X : TopologicalSpace)
  (R : TopologicalSpace.carrier X → TopologicalSpace.carrier X → Type) :=
  space_at (quotient_is_set R) (identification_topology (topology X) R).

Definition attached_space (X Y : TopologicalSpace) (A : Subset (TopologicalSpace.carrier X))
  (f : (∑ x, A x) → TopologicalSpace.carrier Y) :=
  space_at (quotient_is_set (attaching_relation f))
    (attaching_topology (topology X) (topology Y) A f).
