# Rationals and extension of scalars

The equation $dx=n$ characterizes a fraction in any ring where $d$ is a unit. This simple observation explains the design of the rational numbers, the extension of a map out of the integers, and the hypotheses on its target.

## Two levels of equality

```rocq
From HoTTM.Mathematics.Arithmetic Require Import RationalExtension RationalOrder.
Local Open Scope rational_scope.
Example signed : ((-3) // 4) * (2 // 5) = (-6) // 20 := refl _.
Example reduced : (-6) // 20 = (-3) // 10.
Proof. apply (Rational.eq_fraction _ _).2. exact (refl _). Defined.
Example hexadecimal : 0x0F + (-2) // 3 = 43 // 3 := refl _.
Fail Check (1 // 0).
Fail Check (1 // (-2)).
Check (2%Z + (1 // 2)).
Check (3 // 5)%Q.
```

`Fraction` stores two signed integers and a proof of positivity of the denominator. This leaves exactly one place for a sign. Multiplication can return $-6/20$ immediately, without running Euclid's algorithm. Passing from that value to $-3/10$ uses the relation `Fractions.same`, here the equation $(-6)10=(-3)20$. The set quotient makes this relation effective. In the forward direction `(Rational.eq_fraction a b).1` recovers cross multiplication from an equality of quotient points.

Digits use the signed reader and printer even in `rational_scope`. The surrounding operation selects the rational type, and the coercion `Rational.of_integer` inserts an exact integer. A numeral in isolation can therefore have a different inferred type from the whole expression. Use `Check` to inspect the printed expression and `Rational.of_integer 3%Z` when the embedding itself is the subject.

## Denominators and inverses

The notation `x // y` fills the positivity proof with `One.pt`. That works when the sign of the denominator computes. With a variable denominator, pass the evidence explicitly.

```rocq
Definition fraction_with_proof (x y : ℤ) (p : IntegerOrder.positive y) : ℚ :=
  Rational.ratio x y p.
Definition two_thirds_nonzero (e : 2 // 3 = Rational.zero) : Zero :=
  IntegerOrder.nonzero 2%Z One.pt ((Rational.eq_fraction _ _).1 e).
Example reciprocal :
  Rational.inverse (2 // 3) two_thirds_nonzero = 3 // 2 := refl _.
Check Rational.divide.
Check RationalOrder.compare.
```

The inverse needs evidence about the *value*. In the example an equality to zero would imply that the positive integer two is zero. A denominator certificate alone could also accompany $0/3$, whose inverse cannot be formed. For comparison, `RationalOrder.compare x y` returns a sum with three cases, equality, $x<y$, and $y<x$. It can drive an algorithm.

## Extending a map

Suppose $f:\mathbb Z\to R$ is a unital ring map and each permitted $f(d)$ has an explicit inverse. Write $E(n,d)=f(n)f(d)^{-1}$. The proof has three steps.

1. Multiply by $f(d)$. Associativity, commutativity and the inverse law give $f(d)E(n,d)=f(n)$. This is `RationalExtension.clear_denominator`.
2. If $nd'=n'd$, multiply the proposed equality of the two evaluations by both denominator images. Use the first equation and preservation of multiplication. Cancelling the units proves `RationalExtension.respects`, so the formula descends by `Quotient.rec` into the set underlying $R$.
3. A second extension must satisfy the same equation on each representative. Cancellation gives pointwise equality. Passing to an equality of functions uses the project's extensionality principle. The result concerns the underlying maps.

In an ordered field, positivity of the image of each positive integer follows by adding one successively. Zero is excluded, so `FieldStructure.invert_nonzero` supplies the required unit. The more general construction with specified units explains exactly where the ordered-field hypotheses enter.

```rocq
Check RationalExtension.hom.
Check rational_extension.
Check rational_extension_unique.
Example extending_into_Q :
  RingHom.map (rational_extension Rational.field RationalOrder.cone Rational.embedding)
    = RingHom.map (identity_hom Rational.ring) :=
  rational_extension_unique Rational.field RationalOrder.cone Rational.embedding
    (identity_hom Rational.ring) (λ _ ↦ refl _).
```

Here the target is $\mathbb Q$ itself. The first three arguments give the field structure, cone and integer map. The next argument is a candidate extension. Its restriction agrees with the given map by reduction. The uniqueness theorem supplies the equality on *all* rational inputs, including inputs with no exposed representative.

## What if we already have a rational map?

Given a unital ring map from the rationals to a linearly ordered ring, the order results apply directly. A positive rational can be written with positive numerator and denominator. Its image times the positive integer denominator is positive. Reflecting positivity through that multiple gives the strict inequality in the target.

```rocq
From HoTTM.Mathematics.Arithmetic Require Import RationalMaps.
Check rational_extension_extends.
Check RationalMaps.preserves.
Check RationalMaps.reflects.
Check RationalMaps.injective.
```

The extension construction asks how to obtain the map. The order argument assumes it has already been supplied.

[Order from a cone](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md#order-from-a-cone) · [Certified bisection](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
