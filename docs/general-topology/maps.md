# 3. Continuity, subspaces and identity

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/constructions.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Testing a function

Fix $f:X\to Y$ before choosing a topology on either side. Continuity means that $f^{-1}V$ is open whenever $V$ is open. The function `continuous T S f` sends $V$ and its openness proof to precisely that evidence. Thus composing proofs of continuity amounts to taking preimages twice, in reverse order. The [map interface](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Maps.v) orders the **proofs** from source to target.

```rocq
From HoTTM.Mathematics.Topology Require Import SpaceIdentity.
Local Open Scope subset_scope.

Section Tests.
  Context {X Y Z : Type} (T : Topology X) (S : Topology Y) (R : Topology Z).
  Context (f : X → Y) (g : Y → Z).

  Example composite (c : continuous T S f) (d : continuous S R g) :
    continuous T R (g ∘ f) := continuous_compose c d.

  Example test_by_points (h : ∏ x, continuous_at T S f x) :
    continuous T S f := (continuity_at_points T S f).2 h.

  Example test_by_basis {J} {B : J → Subset Y} (b : is_basis S B)
    (h : ∏ j, is_open T (preimage f (B j))) :
    continuous T S f := (continuous_on_basis T b f).2 h.
```

The point test asks for a neighborhood of $x$ inside each inverse image of a neighborhood of $f(x)$. The inverse image itself works as soon as one has such a neighborhood. For the image version `continuous_at_iff_images` the smaller neighborhood is only required to exist. For a generated topology use `continuous_generated` on the generators. In the basis test each point of an open set lies in a basic open contained in it, so locality in the source completes the argument.

There is a useful test involving **every** subset of the source. A closed set containing $f(A)$ pulls back to a closed set containing $A$. Evaluate the intersection definition of closure on that pullback. The resulting inclusion is immediate even though closure may live in a larger universe.

```rocq
  Example preserve_adherence (c : continuous T S f) (A : Subset X) :
    direct_image f (closure T A) ⊆ closure S (direct_image f A) :=
    closure_image c A.

  Example test_by_closure
    (h : ∏ A, direct_image f (closure T A) ⊆ closure S (direct_image f A)) :
    continuous T S f := continuous_of_closure_image T S f h.
End Tests.
```

For the reverse direction take $A=f^{-1}C$ for closed $C$. Its closure maps into $C$, making $A$ fixed by closure. Moving from closed preimages to open preimages involves complement duality. The constructive argument in the forward direction does not require that conversion. See [the closure tests](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Subspaces.v) and [Chapter 2](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md).

## Changing the codomain

A subspace has points $(y,a)$ where $a$ proves $y\in A$. The induced topology is characterized by the projection to $Y$. To corestrict a function, supply its membership proof separately. No continuity condition on that proof occurs.

```rocq
Definition into_part {X Y} (T : Topology X) (S : Topology Y)
  (A : Subset Y) (f : X → Y) (h : ∏ x, A (f x)) (c : continuous T S f) :
  ContinuousMap T (subspace S A) :=
  ContinuousMap.literal {|
    map := λ x ↦ (f x, h x);
    witness := (continuous_into_subspace T S A (λ x ↦ (f x, h x))).2 c |}.

Example underlying {X Y} (T : Topology X) (S : Topology Y)
  (A : Subset Y) (f : X → Y) (h : ∏ x, A (f x)) (c : continuous T S f) (x : X) :
  (into_part T S A f h c x).1 = f x := refl _.
```

Relative opens and closed sets are traces. `relative_closure` identifies closure in the subspace with the trace of the ambient closure of the image. `relative_basis` and `relative_neighborhood_base` likewise let one inherit tests. For a map defined on a union, `paste_open` and `paste_closed` take a single function and continuity of its two restrictions. Defining the single function first settles agreement on the overlap. An embedding combines injectivity and the induced topology. With set-valued target, `embedding_onto_image` packages the comparison with its image as a [homeomorphism](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Homeomorphisms.v).

## Preserving maps and identifying spaces

A homeomorphism includes an actual equivalence and continuity in each direction. For example every equivalence of types is a homeomorphism between their discrete topologies. Function application and composition here retain their computation rules.

```rocq
Definition discrete_change {X Y} (e : X ≃ Y) :
  Homeomorphism (discrete X) (discrete Y) :=
  @Homeomorphism.literal X Y (discrete X) (discrete Y) {|
    homeo_equiv := e;
    homeo_continuous := λ _ _ ↦ One.pt;
    homeo_inverse_continuous := λ _ _ ↦ One.pt |}.

Example consecutive {X Y Z} (e : X ≃ Y) (d : Y ≃ Z) (x : X) :
  homeo_equiv (homeomorphism_compose (discrete_change d) (discrete_change e)) x =
    d (e x) := refl _.

Example pull_back_space {X Y : TopologicalSpace}
  (h : Homeomorphism (topology X) (topology Y))
  (P : TopologicalSpace → Type) (p : P Y) : P X :=
  transport P (homeomorphism_space_eq (inverse_homeomorphism h)) p.
```

For substitution one needs a path. On a fixed carrier, `topology_eq_of_basis` and `topology_eq_of_neighborhoods` give paths by extensionality. With different carriers, [transport_topology](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v) first identifies the transported topology along `ua e` with the target one. Equivalence induction reduces this to equality on a fixed carrier, where continuity of the identity in both directions proves mutual inclusion. Then `space_eq` discards the difference between two witnesses of sethood. This proves `homeomorphism_space_eq`. The reverse construction `space_eq_homeomorphism` uses equality elimination. These two directions alone do not assert that the comparison functions are inverse as higher maps.

For calculation, use `inverse_homeomorphism`, `homeomorphism_id`, or the given equivalence. Transport along a path obtained using univalence need not reduce to the underlying function by conversion. For comparison of arrows use `continuous_map_eq` on the equality of functions. Continuity is a proposition, so the witnesses require no further comparison. This is the basis of the [categorical interface](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/category.md).
