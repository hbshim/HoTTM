# 1 Homotopy type theory · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Category theory →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md)

## 1.1 Equality and equivalence

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md#11-equality-and-equivalence)

[`Eq.concat`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L34) Follow $p$ by $q$.

```text
Eq.concat :
  ∏ {A : Type} {x y z : A}, x = y → y = z → x = z
```

[`ap`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L160) Carry a path through a map.

```text
ap :
  ∏ {A B : Type} (f : A → B) {x y : A}, x = y → f x = f y
```

[`transport`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equality.v#L251) Move a point of a fiber along a path in the base.

```text
transport :
  ∏ {A : Type} (B : A → Type) {x y : A}, x = y → B x → B y
```

[`sigma_eq_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L399) Equality of pairs. A path downstairs and equality upstairs after transport.

```text
sigma_eq_equiv :
  ∏ {A : Type} {B : A → Type} (w w' : ∑ x : A, B x),
  (w = w') ≃ (∑ p : w.1 = w'.1, Sig.lift B p w.2 w'.2)
```

[`PointwiseEquality.happly`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PointwiseEquality.v#L502) A path between functions gives pointwise paths.

```text
PointwiseEquality.happly :
  ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x}, f = g → f ∼ g
```

[`funext`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L712) Go back from pointwise paths to equality.

```text
funext :
  ∏ {A : Type} {B : A → Type} (f g : ∏ x : A, B x), (f ∼ g) = (f = g)
```

[`idtoequiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L25) An equality of types acts as an equivalence.

```text
idtoequiv :
  ∏ {A B : Type}, A = B → A ≃ B
```

[`ua`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Equivalence.v#L43) Univalence goes back. Keep the equivalence for calculation.

```text
ua :
  ∏ {A B : Type}, A ≃ B → A = B
```

## 1.2 How much information survives?

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md#12-how-much-information-survives)

[`PropTrunc`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PropositionalTruncation.v#L22) Remember that a witness exists.

```text
PropTrunc :
  Type → Type
```

[`PropTrunc_rec`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/PropositionalTruncation.v#L71) Use that witness for a proposition.

```text
PropTrunc_rec :
  ∏ {A B : Type}, (∏ x y : B, x = y) → (A → B) → PropTrunc A → B
```

[`lem`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Logic.v#L193) Decide a proposition classically.

```text
lem :
  LEM
```

[`HoTTM.Foundation.Quotient.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Quotient.v#L68) Maps out of a set quotient into a set. Respect the generating relation.

```text
HoTTM.Foundation.Quotient.maps_equiv :
  ∏ {A B : Type} {R : EndoRelation A},
  is_set B → (SetQuotient R → B) ≃ (∑ f : A → B, ∏ a b : A, R a b → f a = f b)
```

[`is_finite`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L10) A finite enumeration exists, without fixing one.

```text
is_finite :
  Type → Type
```

[`cardinal_eq_of_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L130) The number of elements survives a change of presentation.

```text
cardinal_eq_of_equiv :
  ∏ {A B : Type} (f : is_finite A) (g : is_finite B), A ≃ B → cardinal f = cardinal g
```

[`finite_choice_fin`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L257) Finitely many mere inhabitants give a merely inhabited product.

```text
finite_choice_fin :
  ∏ (n : N) (P : Fin n → Type),
  (∏ i : Fin n, PropTrunc (P i)) → PropTrunc (∏ i : Fin n, P i)
```

[`cardinal_product`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L334) Count pairs by multiplying.

```text
cardinal_product :
  ∏ {A B : Type} (f : is_finite A) (g : is_finite B),
  cardinal (finite_product f g) = cardinal f * cardinal g
```

## 1.3 Spaces from generators

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md#13-spaces-from-generators)

[`interval_contraction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L10) The segment contracts the interval.

```text
interval_contraction :
  PtEq.is_contractible Interval
```

[`circle_maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L19) A map out of the circle amounts to a point with a loop.

```text
circle_maps_equiv :
  ∏ P : Type, (∑ b : P, b = b) ≃ (Circle → P)
```

[`suspension_maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Spheres.v#L67) Two poles and a path between their images for each point of the equator.

```text
suspension_maps_equiv :
  ∏ A B : Type, (Suspension A → B) ≃ (∑ s : B × B, A → s.1 = s.2)
```

[`HoTTM.Mathematics.Pushouts.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Pushouts.v#L24) Glue two maps with a chosen homotopy along the span.

```text
HoTTM.Mathematics.Pushouts.maps_equiv :
  ∏ {A B C : Type} (f : C → A) (g : C → B) (P : Type),
  (∑ d : (A → P) × (B → P), ∏ c : C, d.1 (f c) = d.2 (g c)) ≃ (Pushout A B C f g → P)
```

[`HoTTM.Mathematics.SequentialColimits.maps_equiv`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/SequentialColimits.v#L11) A map from each stage and a homotopy across each transition.

```text
HoTTM.Mathematics.SequentialColimits.maps_equiv :
  ∏ {X : ℕ → Type} (f : ∏ n : ℕ, X n → X (Nat.succ n)) (B : Type),
  (∑ φ : ∏ n : ℕ, X n → B, ∏ (n : ℕ) (x : X n), φ n x = φ (Nat.succ n) (f n x))
  ≃ (colimit X f → B)
```

See [univalent categories](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#22-univalence-and-equivalence) and [cardinality in number theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-number-theory.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/hott.md)
