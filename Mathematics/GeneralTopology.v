(** * General topology on sets
    Experimental development. This file collects the constructions currently available. *)
From HoTTM.Mathematics.Topology Require Export ProductBases ProjectionExample Attaching.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.

Definition discrete_space (X : Type) (s : is_set X) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := X; carrier_set := s; topology := discrete X |}.

Definition indiscrete_space (X : Type) (s : is_set X) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := X; carrier_set := s; topology := indiscrete X |}.

Definition subspace_of (X : TopologicalSpace) (A : Subset (TopologicalSpace.carrier X)) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := ∑ x, A x; carrier_set := subset_points_set (TopologicalSpace.carrier_set X) A;
     topology := subspace (topology X) A |}.

Definition product_space {J} (X : J → TopologicalSpace) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := ∏ j, TopologicalSpace.carrier (X j); carrier_set := forall_is_set (λ j ↦ TopologicalSpace.carrier_set (X j));
     topology := product_topology (λ j ↦ topology (X j)) |}.

Definition sum_space {J} (s : is_set J) (X : J → TopologicalSpace) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := ∑ j, TopologicalSpace.carrier (X j); carrier_set := sigma_is_set s (λ j ↦ TopologicalSpace.carrier_set (X j));
     topology := sum_topology (λ j ↦ topology (X j)) |}.

Definition identification_space (X : TopologicalSpace) (R : TopologicalSpace.carrier X → TopologicalSpace.carrier X → Type) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := SetQuotient R; carrier_set := quotient_is_set R; topology := identification_topology (topology X) R |}.

Definition attached_space (X Y : TopologicalSpace) (A : Subset (TopologicalSpace.carrier X)) (f : (∑ x, A x) → TopologicalSpace.carrier Y) :
  TopologicalSpace :=
  TopologicalSpace.literal {| carrier := attaching_space A f; carrier_set := quotient_is_set (attaching_relation f);
     topology := attaching_topology (topology X) (topology Y) A f |}.

