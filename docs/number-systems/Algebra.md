# One set with two operations

The same carrier supports an additive group and a multiplicative monoid. The additive group calls its operation `multiply` just as an arbitrary group does. A ring client must distinguish that operation from multiplication in the multiplicative monoid.

## Inspect the two parents

```rocq
From HoTTM.Mathematics Require Import Algebra.OrderedRings Arithmetic.IntegerComparison.

Example carriers (R : Ring) :
  AbelianGroup.carrier (Ring.additive R) =
  Monoid.carrier (Ring.multiplicative R) := refl _.

Example addition (R : Ring) :
  Group.multiply (AbelianGroup.group (Ring.additive R)) = Ring.add R := refl _.
Example product (R : Ring) :
  Semigroup.multiply (Monoid.semigroup (Ring.multiplicative R)) = Ring.mul R := refl _.

Fail Check HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.fundamental_theorem_of_arithmetic.
Fail Check HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.fermat_little_theorem.
```

Both paths to the carrier reduce to the same field. This is the point of sharing it in the flat structure. A proof about an element of the additive carrier can use the same element as an argument to the monoid operation without transport. Each `Fail Check` also guards the import boundary. Loading either application silently would make the example fail.

```rocq
Definition Zring := underlying_ring SignedRing.ring.
Example zero_unit : AbelianGroup.identity (Ring.additive Zring) = 0%Z := refl _.
Example one_unit : Monoid.identity (Ring.multiplicative Zring) = 1%Z := refl _.
Example separate : Ring.one Zring = Ring.zero Zring → Zero :=
  IntegralDomainStructure.nontrivial SignedRing.domain.
Example signed_product : Ring.mul Zring (-3)%Z 4%Z = (-12)%Z := refl _.
```

Forgetting commutativity with `underlying_ring` leaves the operations computable. The proof that the two units differ uses the domain hypothesis. A calculation with the bare ring interface cannot assume it. For noncommuting factors keep the order of the arguments to `Ring.mul`.

## Building and composing maps

```rocq
Definition twice_identity (A : CommutativeRing) : RingHom A A :=
  compose_hom (identity_hom A) (identity_hom A).
Example compute_map (A : CommutativeRing) (a : A) :
  RingHom.map (twice_identity A) a = a := refl _.
Check RingHom.preserves_mul.
Check PositiveCone.positive.
Check LinearOrderStructure.split_sum.
```

The first explicit argument of `compose_hom g f` acts last. The source, middle and target rings are inferred from the two maps. To rewrite a product under a map, use `RingHom.preserves_mul` with the map followed by the two factors. An equality of the underlying functions and an equality of entire homomorphism records are different goals.

## Order from a cone

A cone $P$ on a commutative ring excludes zero, contains one and is closed under addition and multiplication. Define $x<y$ by $P(y-x)$ and $x\le y$ by the impossibility of $y<x$. For example, transitivity follows from the sum of $y-x$ and $z-y$ after cancelling the middle terms. The ring equalities perform the rearrangement. The cone law supplies positivity.

The extra fields of `LinearOrderStructure` have distinct jobs. Tightness recovers zero when neither a value nor its negative is positive. Splitting a positive sum gives a *merely inhabited* disjunction. This suffices for a proposition-valued proof of cotransitivity by writing $z-x=(y-x)+(z-y)$. A function that has to choose an interval needs actual case data. The [rational comparison](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) supplies it.

[Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md) · [Signed calculations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md)
