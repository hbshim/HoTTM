# Working across number systems

For a calculation with more than one carrier, specify the conversions and place the scope on the whole expression. The following import packages the real field and its concrete complex and quaternion algebras. For a calculation using only integers or rationals, the [smaller imports](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) suffice.

```rocq
From HoTTM.Mathematics Require Import NumberSystems.
Import NumberLine.
Local Opaque RationalScale.line RealRing.mul CutAddition.add CutAddition.neg.

Example scalar_route (n : ℕ) :
  quaternion (complex (of_natural n)) =
  scalar (of_rational (Rational.of_integer (Integer.of_nat n))) := refl _.

Example square_i : (i * i = -(1))%complex :=
  ComplexNumbers.i_squared RealRing.ring.
Example products : (quaternion i * j = k)%quaternion :=
  Hamilton.ij RealRing.ring.
Example opposite : (j * quaternion i = -k)%quaternion :=
  Hamilton.ji RealRing.ring.
```

Here `i` is a complex number, so the last two products explicitly send it into the quaternion algebra. The map `of_natural` is the composite through signed integers and rational numbers. `scalar_route` compares two paths that reduce to the same expression. The laws for $i,j,k$ need proofs because they use the base ring laws.

## Put a hypothesis on the intended zero

```rocq
Example invert (x : ℍ) (h : unequal x 0%quaternion) :
  (quaternion_inverse x h * x = 1)%quaternion :=
  inverse_left x h.

Example absolute_product (x y : ℂ) :
  ComplexNorm.norm (x * y)%complex =
    (ComplexNorm.norm x * ComplexNorm.norm y)%real :=
  ComplexNorm.product x y.
```

The type of `x` controls which nonzero hypothesis is needed. The multiplication under `ComplexNorm.norm` has complex inputs. On the right, the two factors are reals. The scopes choose the operations while the conversion functions change the carriers. No rounding is performed.

## Using the real line in both interfaces

Let $x,y$ be points of the real field. The metric distance is the norm of the scalar image of their difference. It uses the same carrier, so no coercion or transport between two real lines is necessary. Importing the metric chapter leaves the rational scope available. Use `%Q` on the entire rational expression.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.
Example mixed_fraction : (2 + (1 // 2) = 5 // 2)%Q := refl _.
Example real_sample (x y : ℝ) :
  distance real_metric x y = real_distance x y := refl _.
Example with_the_same_tail (p : ℕ → ℝ) (c : RealLimits.cauchy p)
    (e : RationalScale.E) (n i : ℕ) (t : RealLimits.tail p e n) (h : nat_le n i) :
  (real_distance (p i) (RealLimits.limit p c) ≤ (error_radius e).1)%metric :=
  real_metric_error p c t i h.
```

Notice that the conclusion uses the original $i \ge n$ and the same $e$. For a strict ball, first choose a smaller error. See [closed error bounds](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md#the-real-line-and-closed-error-bounds) for the distinction.

[Embedding declarations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/NumberSystems.md) · [Ordinary norms](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
