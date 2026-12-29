# 2 Category theory

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Homotopy type theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md) · [Algebra →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/algebra.md)

## 2.1 From arrows to diagrams

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#21-from-arrows-to-diagrams)

[`Category.Category`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L13) Objects, arrows, identities and composition.

[`Functor.Functor`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L52) Object and arrow maps preserving the two operations.

[`NaturalTransformation.NaturalTransformation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L566) A component at each object. Every naturality square commutes.

[`eq_to_iso`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L255) Equality of objects gives an isomorphism.

[`terminal_isomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L296) Two terminal objects are canonically isomorphic.

## 2.2 Univalence and equivalence

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Equivalences.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#22-univalence-and-equivalence)

[`categorically_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L309) Recover equality from isomorphism via the inverse of `eq_to_iso`.

[`equivalence_of_essential_surjectivity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Equivalences.v#L47) Full faithfulness and essential surjectivity suffice with univalent source and hom-sets in the target.

[`functor_category_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/FunctorCategories.v#L64) Univalence passes from the target with hom-sets to the functor category.

[`set_category_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/FunctorCategories.v#L120) Bijections identify sets.

## 2.3 Representation

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#23-representation)

[`yoneda`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L37) $\mathrm{Nat}(C(r,-),F)\simeq F(r)$. Evaluate at the identity.

[`yoneda_fully_faithful`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L111) Recover the arrows between objects from the arrows between their presheaves.

[`representation_of_universal_element`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L122) A universal element exhibits a representing object.

[`rezk_completion`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/UnivalentCompletion.v#L37) Take the full image of Yoneda in presheaves.

[`completion_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/UnivalentCompletion.v#L50) The Rezk completion identifies isomorphic objects by equality.

## 2.4 Limits and kernels

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#24-limits-and-kernels)

[`is_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L53) A limit cone is terminal among cones on the diagram.

[`limit_isomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L60) Apply `terminal_isomorphism` to limiting cones.

[`set_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L178) Compatible tuples with coordinate projections.

[`equalizer_monic`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Kernels.v#L45) The equalizer arrow is monic.

[`kernel_of_monomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Kernels.v#L63) The zero object supplies a kernel of a mono.

## 2.5 Adjoints and monads

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#25-adjoints-and-monads)

[`Adjunction.Adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v#L18) Transpose across a natural equivalence of hom-sets.

[`unit_is_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v#L84) The unit component gives a universal arrow.

[`right_adjoint_preserves_limits`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L124) Transpose the cone, factor, transpose back.

[`left_kan_along_left_adjoint`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/KanExtensions.v#L73) For $K\dashv R$, extend $F$ along $K$ by $F R$.

[`monad_of_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Monads.v#L36) Compose the right adjoint after the left.

[`free_algebra_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Monads.v#L177) The free algebra represents maps from its generators.

See [equality of types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md) and [inverse limits of spaces](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/topology.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md)
