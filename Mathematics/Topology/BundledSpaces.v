(** * Spaces with a specified separation or compactness property *)
From HoTTM.Mathematics.Topology Require Export SpaceIdentity CompactSubsets.

Local Unset Polymorphic Inductive Cumulativity.
Prod Inductive HausdorffSpace :=
    space ( carrier; carrier_set; topology ) :> TopologicalSpace;
  separation : hausdorff topology.

(** As for [Topology], the cover tests have fixed universe levels.
    Keep polymorphism without inferring cumulative variance through them. *)
Prod Inductive CompactHausdorffSpace :=
  hausdorff_space ( carrier; carrier_set; topology; separation ) :> HausdorffSpace;
          witness : compact_space topology.
Local Set Polymorphic Inductive Cumulativity.

(** The homeomorphism acts on the underlying spaces. Both the objects
    and their fixed-parent structures are available from the declarations. *)
Definition forget_compact (K : CompactHausdorffSpace) : TopologicalSpace :=
  HausdorffSpace.space (CompactHausdorffSpace.hausdorff_space K).

(** A pair carries a distinguished subset. A pointed space instead
    carries a term of the carrier, so no choice of a point is implicit. *)
Prod Inductive TopologicalPair :=
   space ( carrier; carrier_set; topology ) :> TopologicalSpace;
  subset : Subset carrier.

Prod Inductive PointedSpace :=
  space ( carrier; carrier_set; topology ) :> TopologicalSpace;
  point : carrier.

Definition map_of_pairs (X Y : TopologicalPair)
  (f : ContinuousMap (TopologicalPair.topology X) (TopologicalPair.topology Y)) :=
  (TopologicalPair.subset X ⊆ preimage f (TopologicalPair.subset Y))%subset.

Definition pointed_map (X Y : PointedSpace)
  (f : ContinuousMap (PointedSpace.topology X) (PointedSpace.topology Y)) :=
  f (PointedSpace.point X) = PointedSpace.point Y.

Section Retractions.
  Context {X : Type} (T : Topology X) (A : Subset X).
  Let inc := @Sig.pr1 X (λ x ↦ HProp.carrier (A x)).
  Definition retraction (r : ContinuousMap T (subspace T A)) :=
    r ∘ inc ∼ id _.
  Definition retract := exists_merely retraction.

  (** The fixed points of the composite are exactly the retract. *)
  Definition retract_closed (s : is_set X) (h : hausdorff T) (a : retract) : closed T A.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (closed T A)) _ a). intros [r e].
    pose (c := continuous_compose (ContinuousMap.witness r) (induced_continuous T inc)).
    assert (p : equalizer s (inc ∘ r) (id X) = A).
    { apply subset_ext.
      - intros x b. exact (transport (λ y ↦ HProp.carrier (A y)) b (r x).2).
      - intros x b. exact (ap inc (e (x,b))). }
    exact (transport (λ U ↦ HProp.carrier (closed T U)) p (equalizer_closed s h c (continuous_id T))).
  Defined.
End Retractions.
