# 1 Homotopy type theory

[Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Category theory →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md)

## 1.1 Equality and equivalence

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md#11-equality-and-equivalence)

[`Eq.concat`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L34) Follow $p$ by $q$.

[`ap`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L160) Carry a path through a map.

[`transport`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L251) Move a point of a fiber along a path in the base.

[`sigma_eq_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L399) Equality of pairs. A path downstairs and equality upstairs after transport.

[`PointwiseEquality.happly`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PointwiseEquality.v#L502) A path between functions gives pointwise paths.

[`funext`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L712) Go back from pointwise paths to equality.

[`idtoequiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L25) An equality of types acts as an equivalence.

[`ua`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L43) Univalence goes back. Keep the equivalence for calculation.

## 1.2 How much information survives?

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md#12-how-much-information-survives)

[`PropTrunc`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PropositionalTruncation.v#L22) Remember that a witness exists.

[`PropTrunc_rec`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PropositionalTruncation.v#L71) Use that witness for a proposition.

[`lem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Logic.v#L193) Decide a proposition classically.

[`HoTTM.Foundation.Quotient.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Quotient.v#L68) Maps out of a set quotient into a set. Respect the generating relation.

[`is_finite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L10) A finite enumeration exists, without fixing one.

[`cardinal_eq_of_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L130) The number of elements survives a change of presentation.

[`finite_choice_fin`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L257) Finitely many mere inhabitants give a merely inhabited product.

[`cardinal_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L334) Count pairs by multiplying.

## 1.3 Spaces from generators

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md#13-spaces-from-generators)

[`interval_contraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L10) The segment contracts the interval.

[`circle_maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L19) A map out of the circle amounts to a point with a loop.

[`suspension_maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L67) Two poles and a path between their images for each point of the equator.

[`HoTTM.Mathematics.Pushouts.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Pushouts.v#L24) Glue two maps with a chosen homotopy along the span.

[`HoTTM.Mathematics.SequentialColimits.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/SequentialColimits.v#L11) A map from each stage and a homotopy across each transition.

See [univalent categories](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#22-univalence-and-equivalence) and [cardinality in number theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/number-theory.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Checked types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md)
