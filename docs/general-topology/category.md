# 8. The category of spaces

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Previous](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/connectedness.md) · [Next](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/uniformity.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Continuous maps as arrows

A topological space is an object of `topological_spaces`. Its points form a set, though the **type of spaces** need not be a set. The [category definition](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalSpaces.v) takes `continuous_maps X Y` as the hom type. This is the same `ContinuousMap` used for topologies on fixed carriers in [Chapter 3](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md). Its map field coerces to a function. `morphism` packages a function and its continuity proof. The general categorical API supplies identities, composition and functors.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology CategoryTheory.
Local Notation Top := topological_spaces.
Local Notation points := TopologicalSpace.carrier.

Section Arrows.
  Context {X Y Z : TopologicalSpace}
    (f : continuous_maps X Y) (g : continuous_maps Y Z).

  Example evaluate_composite (x : points X) :
    ContinuousMap.map (Category.compose Top g f) x = g (f x) := refl _.

  Example forget_arrow (x : points X) :
    QuiverMorphism.map1 underlying_set_functor f x = f x := refl _.

  Example compare_arrows (k : continuous_maps X Y)
    (h : ContinuousMap.map f ∼ ContinuousMap.map k) : f = k :=
    continuous_map_eq f k (funext_equiv _ _ h).
End Arrows.
```

Continuity is proposition-valued, so equality of maps suffices in the third example. Functions into a set form a set. This proves `topological_spaces_have_hom_sets`, the hypothesis needed by the category of cones. `QuiverMorphism.map0` acts on objects and `map1` on arrows. The forgetful functor simply projects to carriers and functions. The two possible choices of extreme topology give adjunctions
$$
\mathrm{Discrete}\dashv U\dashv\mathrm{Indiscrete}.
$$
For the first, any underlying function out of the discrete space is continuous. For the second, any underlying function into the indiscrete space is continuous. The two hom equivalences in `discrete_space_adjunction` and `indiscrete_space_adjunction` retain that function. The object universe and the hom universe of a category are separate parameters. The set of points need not be as large as the category of all such sets.

## Isomorphism, equivalence and equality

An isomorphism uses equations of arrows. A homeomorphism uses a carrier equivalence and the two continuity proofs. The two conversions preserve the underlying map on open inputs.

```rocq
Section Change.
  Context {X Y : TopologicalSpace}.

  Example keep_values (h : Homeomorphism (topology X) (topology Y)) (x : points X) :
    homeo_equiv (isomorphism_homeomorphism (homeomorphism_isomorphism h)) x =
      homeo_equiv h x := refl _.

  Definition change_object (i : Isomorphism Top X Y) : X = Y :=
    homeomorphism_space_eq (isomorphism_homeomorphism i).
End Change.
```

The last step uses the structure identity argument of [SpaceIdentity](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/SpaceIdentity.v). Having a function from isomorphisms to paths does not by itself establish categorical univalence. That stronger assertion would also identify the comparison with an inverse of the canonical equality-to-isomorphism map.

## A limit from compatible tuples

Suppose $F:J\to\mathrm{Top}$ is a diagram. Forget the topologies and take the set limit. Its points are compatible families. Equip this set with the initial topology for the legs of that cone. The projection equations still hold as equations of continuous maps because continuity witnesses are unique. For a new cone, factor the underlying cone uniquely in sets. Each component of the factorization is a continuous leg, so [initial universality](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/constructions.md) proves continuity of the factorization itself.

[TopologicalLimits](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/TopologicalLimits.v) implements this argument using [the general limit interface](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v). A cone is a vertex paired with a natural transformation. The universal property says that for every cone the type of factoring arrows together with their commuting triangles is contractible. Its center gives both a map and its equations.

```rocq
Section Diagram.
  Context {J : Category} (F : Functor J Top).

  Definition project_to_limit (a : cones F) :
    continuous_maps a.1 (inverse_limit_space F) :=
    ((inverse_limit_universal F a).1).1.

  Example projection_equation (a : cones F) (j : J) :
    Category.compose Top
      (NaturalTransformation.component (inverse_limit_cone F).2 j)
      (project_to_limit a) = NaturalTransformation.component a.2 j :=
    ((inverse_limit_universal F a).1).2 j.

  Example underlying_limit :
    is_limit (Functoriality.compose underlying_set_functor F)
      set_category_has_hom_sets (map_cone underlying_set_functor (inverse_limit_cone F)) :=
    forget_limit F _ (inverse_limit_universal F).
End Diagram.
```

The last line invokes preservation of limits by a right adjoint through [Adjunctions](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v) and the limit library. It applies to any limiting cone, even one constructed differently. For a sequence of bonding maps use this interface once the diagram is supplied. The universal property by itself does not prove that the type of compatible tuples is inhabited.

## Dense arrows and universal extensions

[Bundled spaces](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/BundledSpaces.v) give a full subcategory of Hausdorff spaces and the inclusion of compact Hausdorff spaces. In the former `dense_epimorphism` converts agreement after a dense map into equality. The separation of the **target** of the two test maps is essential here.

Fix a continuous $i:X\to K$ with $K$ compact Hausdorff. The property `universal_compactification i` asks for a universal arrow to that inclusion. If the range is dense, mere existence of extensions into every compact Hausdorff space suffices by `universal_of_extensions`. Two extensions agree on the image, hence everywhere. The type of extensions is therefore a proposition. Eliminating mere existence into this type gives its center.

```rocq
Section Extension.
  Context {X : TopologicalSpace} {K : CompactHausdorffSpace}
    (i : continuous_maps X (forget_compact K)) (u : universal_compactification i)
    (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)).

  Definition extend_map : continuous_maps (forget_compact K) (forget_compact Y) :=
    (unique_extension i u Y f).1.1.

  Example agrees_on_source : Category.compose Top extend_map i = f :=
    (unique_extension i u Y f).1.2.
End Extension.
```

This is an interface for using or recognizing a universal extension. Existence of a suitable compactification and the embedding assertion in the [topological definition](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/compactness.md) are separate mathematical problems. The argument introduces no operator selecting extensions from arbitrary inhabited types.
