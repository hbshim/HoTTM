# 2 Category theory · Checked types

[Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md)

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [← Homotopy type theory](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md) · [Algebra →](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-algebra.md)

## 2.1 From arrows to diagrams

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#21-from-arrows-to-diagrams)

[`Category.Category`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L13) Objects, arrows, identities and composition.

```text
Category.Category :
  Type
```

[`Functor.Functor`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L52) Object and arrow maps preserving the two operations.

```text
Functor.Functor :
  Category → Category → Type
```

[`NaturalTransformation.NaturalTransformation`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L566) A component at each object. Every naturality square commutes.

```text
NaturalTransformation.NaturalTransformation :
  ∏ {C D : Category}, Functor C D → Functor C D → Type
```

[`eq_to_iso`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L255) Equality of objects gives an isomorphism.

```text
eq_to_iso :
  ∏ {C : Category} {x y : C}, x = y → Isomorphism C x y
```

[`terminal_isomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L296) Two terminal objects are canonically isomorphic.

```text
terminal_isomorphism :
  ∏ {C : Category} {s t : C}, is_terminal C s → is_terminal C t → Isomorphism C s t
```

## 2.2 Univalence and equivalence

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Equivalences.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#22-univalence-and-equivalence)

[`categorically_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Foundation/Category.v#L309) Recover equality from isomorphism via the inverse of `eq_to_iso`.

```text
categorically_univalent :
  Category → Type
```

[`equivalence_of_essential_surjectivity`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Equivalences.v#L47) Full faithfulness and essential surjectivity suffice with univalent source and hom-sets in the target.

```text
equivalence_of_essential_surjectivity :
  ∏ {C D : Category} (F : Functor C D),
  fully_faithful F
  → has_hom_sets D
    → categorically_univalent C → essentially_surjective F → CategoryEquivalence C D
```

[`functor_category_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/FunctorCategories.v#L64) Univalence passes from the target with hom-sets to the functor category.

```text
functor_category_univalent :
  ∏ (C D : Category) (sets : has_hom_sets D),
  categorically_univalent D → categorically_univalent (functor_category C D sets)
```

[`set_category_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/FunctorCategories.v#L120) Bijections identify sets.

```text
set_category_univalent :
  categorically_univalent set_category
```

## 2.3 Representation

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#23-representation)

[`yoneda`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L37) $\mathrm{Nat}(C(r,-),F)\simeq F(r)$. Evaluate at the identity.

```text
yoneda :
  ∏ (C : Category) (sets : has_hom_sets C) (r : C) (F : Functor C set_category),
  NaturalTransformation (covariant_hom C sets r) F
  ≃ TruncatedType.carrier (QuiverMorphism.map0 F r)
```

[`yoneda_fully_faithful`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L111) Recover the arrows between objects from the arrows between their presheaves.

```text
yoneda_fully_faithful :
  ∏ (C : Category) (sets : has_hom_sets C), fully_faithful (yoneda_embedding C sets)
```

[`representation_of_universal_element`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Representability.v#L122) A universal element exhibits a representing object.

```text
representation_of_universal_element :
  ∏ {C : Category} (sets : has_hom_sets C) (F : Functor C set_category)
  (u : UniversalElement F),
  NaturalIsomorphism set_category_has_hom_sets
    (covariant_hom C sets (UniversalElement.obj u)) F
```

[`rezk_completion`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/UnivalentCompletion.v#L37) Take the full image of Yoneda in presheaves.

```text
rezk_completion :
  ∏ C : Category, has_hom_sets C → Category
```

[`completion_univalent`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/UnivalentCompletion.v#L50) The Rezk completion identifies isomorphic objects by equality.

```text
completion_univalent :
  ∏ (C : Category) (sets : has_hom_sets C),
  categorically_univalent (rezk_completion C sets)
```

## 2.4 Limits and kernels

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#24-limits-and-kernels)

[`is_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L53) A limit cone is terminal among cones on the diagram.

```text
is_limit :
  ∏ {J C : Category} (F : Functor J C), has_hom_sets C → cones F → Type
```

[`limit_isomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L60) Apply `terminal_isomorphism` to limiting cones.

```text
limit_isomorphism :
  ∏ {J C : Category} (F : Functor J C) (sets : has_hom_sets C) {a b : cones F},
  is_limit F sets a → is_limit F sets b → Isomorphism (cone_category F sets) a b
```

[`set_limit`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L178) Compatible tuples with coordinate projections.

```text
set_limit :
  ∏ {J : Category} (F : Functor J set_category),
  is_limit F set_category_has_hom_sets (projection_cone F)
```

[`equalizer_monic`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Kernels.v#L45) The equalizer arrow is monic.

```text
equalizer_monic :
  ∏ {C : Category} {x y : C} {f g : QuiverH.Hom C x y} (e : Equalizer f g),
  is_monomorphism (Equalizer.arrow e)
```

[`kernel_of_monomorphism`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Kernels.v#L63) The zero object supplies a kernel of a mono.

```text
kernel_of_monomorphism :
  ∏ {C : Category},
  has_hom_sets C
  → ∏ (z : ZeroObject C) {x y : C} (f : QuiverH.Hom C x y),
    is_monomorphism f → Kernel z f
```

## 2.5 Adjoints and monads

[Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md#25-adjoints-and-monads)

[`Adjunction.Adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v#L18) Transpose across a natural equivalence of hom-sets.

```text
Adjunction.Adjunction :
  ∏ {C D : Category}, Functor C D → Functor D C → Type
```

[`unit_is_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Adjunctions.v#L84) The unit component gives a universal arrow.

```text
unit_is_universal :
  ∏ {C D : Category} {F : Functor C D} {G : Functor D C} (a : Adjunction F G)
  (x : C), is_universal_arrow G (adjunction_unit_component a x)
```

[`right_adjoint_preserves_limits`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Limits.v#L124) Transpose the cone, factor, transpose back.

```text
right_adjoint_preserves_limits :
  ∏ {J C D : Category} {L : Functor C D} {G : Functor D C},
  Adjunction L G
  → ∏ (F : Functor J D) (sc : has_hom_sets C) (sd : has_hom_sets D) (l : cones F),
    is_limit F sd l → is_limit (Functoriality.compose G F) sc (map_cone G l)
```

[`left_kan_along_left_adjoint`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/KanExtensions.v#L73) For $K\dashv R$, extend $F$ along $K$ by $F R$.

```text
left_kan_along_left_adjoint :
  ∏ {A B D : Category} {K : Functor A B} {R : Functor B A} (a : Adjunction K R)
  (F : Functor A D),
  has_hom_sets D
  → is_left_kan_extension K F (Functoriality.compose F R)
      (kan_unit_of_adjunction a F)
```

[`monad_of_adjunction`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Monads.v#L36) Compose the right adjoint after the left.

```text
monad_of_adjunction :
  ∏ {C D : Category} {F : Functor C D} {G : Functor D C}, Adjunction F G → Monad C
```

[`free_algebra_universal`](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/CategoryTheory/Monads.v#L177) The free algebra represents maps from its generators.

```text
free_algebra_universal :
  ∏ {C : Category} (M : Monad C),
  has_hom_sets C
  → ∏ (x : C) (a : MonadAlgebra M),
    algebra_morphisms M (free_algebra M x) a
    ≃ QuiverH.Hom C x (MonadAlgebra.carrier a)
```

See [equality of types](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md) and [inverse limits of spaces](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md).

[All fields](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md) · [Brief outline](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/category.md)
