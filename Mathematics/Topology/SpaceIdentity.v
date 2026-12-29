(** * Maps, transport and identity of spaces *)
From HoTTM.Mathematics.Topology Require Export Homeomorphisms.
From HoTTM.Mathematics Require Import UnivalentFamilies SetsAndEmbeddings.
Local Open Scope subset_scope.

(** A morphism between specified spaces. The unbundled condition
    [continuous T S f] remains useful for a map already in hand. *)
Prod Inductive ContinuousMap {X Y : Type} (T : Topology X) (S : Topology Y) :=
      map :> X → Y;
  witness : continuous T S map.
Export ContinuousMap (ContinuousMap(..)).
Export (coercions) ContinuousMap.
Arguments ContinuousMap.map {X Y T S} _ _.
Arguments ContinuousMap.witness {X Y T S} _ _ _.

Definition continuous_is_prop {X Y} (T : Topology X) (S : Topology Y) (f : X → Y) :
  is_prop (continuous T S f) :=
  prop_valued_pi_is_prop (λ V ↦ prop_valued_pi_is_prop (λ _ ↦ HProp.witness (is_open T (preimage f V)))).

Section Maps.
  Context {X Y : Type} {T : Topology X} {S : Topology Y}.

  Definition continuous_map_eq (f g : ContinuousMap T S)
    (p : ContinuousMap.map f = ContinuousMap.map g) : f = g.
  Proof.
    revert p. elim f using ContinuousMap.ContinuousMap_rect. intros u c.
    elim g using ContinuousMap.ContinuousMap_rect. intros v d e.
    change (u = v) in e. revert d. elim e using eq_dom_rect. intro d.
    exact (ap (λ h ↦ @ContinuousMap.literal X Y T S {| map := u; witness := h |})
      (continuous_is_prop T S u c d)).
  Defined.

  Definition continuous_maps_set (t : is_set Y) : is_set (ContinuousMap T S) :=
    set_of_reflexive_prop_relation
      (λ f g : ContinuousMap T S ↦ ContinuousMap.map f = ContinuousMap.map g)
      (λ _ ↦ refl _) (λ _ _ ↦ forall_is_set (λ _ ↦ t) _ _) continuous_map_eq.
End Maps.

Definition homeomorphism_id {X} (T : Topology X) : Homeomorphism T T :=
  Homeomorphism.literal {| homeo_equiv := id_equiv X; homeo_continuous := continuous_id T;
    homeo_inverse_continuous := continuous_id T |}.

Definition homeomorphism_compose {X Y Z} {T : Topology X} {S : Topology Y} {R : Topology Z}
  (g : Homeomorphism S R) (f : Homeomorphism T S) : Homeomorphism T R :=
  Homeomorphism.literal {|
    homeo_equiv := (homeo_equiv g ∘ homeo_equiv f)%_equiv;
    homeo_continuous := continuous_compose (homeo_continuous f) (homeo_continuous g);
    homeo_inverse_continuous :=
      continuous_compose (homeo_inverse_continuous g) (homeo_inverse_continuous f) |}.

(** On a fixed carrier one can substitute equal topologies in any family. *)
Definition topology_eq_of_basis {X J} {T S : Topology X} {B : J → Subset X}
  (a : is_basis T B) (b : is_basis S B) : T = S :=
  topology_ext T S (λ U u ↦ (b U).2 ((a U).1 u)) (λ U u ↦ (a U).2 ((b U).1 u)).

Definition topology_eq_of_neighborhoods {X} (T S : Topology X)
  (h : ∏ x U, neighborhood T x U ↔ neighborhood S x U) : T = S :=
  topology_ext T S
    (λ U u ↦ open_local S U (λ x a ↦ (h x U).1 (open_neighborhood T u a)))
    (λ U u ↦ open_local T U (λ x a ↦ (h x U).2 (open_neighborhood S u a))).

(** Reduce the carrier equivalence to the identity. Then continuity in
    both directions is precisely equality of the two families of opens. *)
Definition transport_topology {X Y} (T : Topology X) (S : Topology Y) (e : X ≃ Y)
  (c : continuous T S e) (d : continuous S T (Equiv.inverse e)) :
  transport Topology (ua e) T = S.
Proof.
  revert S c d.
  refine '(equiv_induction (λ Z (f : X ≃ Z) ↦ ∏ R : Topology Z,
    continuous T R f → continuous R T (Equiv.inverse f) → transport Topology (ua f) T = R) _ Y e).
  intros R u v. rewrite (ua_id_equiv X). exact (topology_ext T R v u).
Defined.

Definition space_at {X} (s : is_set X) (T : Topology X) : TopologicalSpace :=
  TopologicalSpace.literal {| carrier := X; carrier_set := s; topology := T |}.

Definition space_eq {X Y : Type} (s : is_set X) (t : is_set Y) (T : Topology X) (S : Topology Y)
  (p : X = Y) (q : transport Topology p T = S) : space_at s T = space_at t S.
Proof.
  revert t S q. elim p using eq_dom_rect. intros t S q.
  assert (e : s = t).
  { exact (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop
      (λ y ↦ HProp.witness (propositionality_prop (x = y)))) s t). }
  exact (ap (λ a ↦ space_at a T) e · ap (space_at t) q)%_eq.
Defined.

(** @math [7.2.90] A homeomorphism identifies the bundled spaces by equality. *)
Definition homeomorphism_space_eq {X Y : TopologicalSpace} (h : Homeomorphism (topology X) (topology Y)) :
  X = Y.
Proof.
  revert h. elim X using TopologicalSpace.TopologicalSpace_rect. intros A s T.
  elim Y using TopologicalSpace.TopologicalSpace_rect. intros B t S h.
  exact (space_eq s t T S (ua (homeo_equiv h))
    (transport_topology T S (homeo_equiv h) (homeo_continuous h) (homeo_inverse_continuous h))).
Defined.

(** @math [7.2.100] Transport along an equality of spaces supplies a homeomorphism. *)
Definition space_eq_homeomorphism {X Y : TopologicalSpace} (e : X = Y) :
  Homeomorphism (topology X) (topology Y).
Proof. elim e using eq_rect. intro Z. exact (homeomorphism_id (topology Z)). Defined.

Definition discrete_space (X : Type) (s : is_set X) := space_at s (discrete X).
Definition indiscrete_space (X : Type) (s : is_set X) := space_at s (indiscrete X).

(** Retain both maps as concrete data when operating on spaces. *)
Definition inverse_homeomorphism {X Y} {T : Topology X} {S : Topology Y}
  (h : Homeomorphism T S) : Homeomorphism S T :=
  Homeomorphism.literal {| homeo_equiv := (homeo_equiv h)⁻¹%_equiv;
     homeo_continuous := homeo_inverse_continuous h;
     homeo_inverse_continuous := homeo_continuous h |}.
