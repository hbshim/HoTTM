# Number systems and arithmetic

[Mathematical reference](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Former names](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Moves.md)

These experimental subjects live under `HoTTM.Mathematics`. Start with the
[arithmetic client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/NumberSystems.v), the
[real-number client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/RealNumbers.v) and the
[Hamilton client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/Hamilton.v). The
[ordered tower](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/OrderedTower.v) exercises the concrete
fields and both norms in one fresh process. The [qualified migration table](https://github.com/hbshim/HoTTM/blob/main/docs/declaration-renames.tsv)
records declaration addresses, including generated fields.

## Where the two applications went

The first column identifies the old root file. The second gives the new
modules relative to `HoTTM.Mathematics`.

| Old file and subject | New imports in reading order |
| --- | --- |
| FundamentalTheoremOfArithmetic, natural arithmetic and formal differences | `Arithmetic.NaturalArithmetic`, `Arithmetic.FormalDifferences` |
| FundamentalTheoremOfArithmetic, algebra and factorization | `Algebra.CommutativeRings`, `Algebra.Divisibility`, `Algebra.Factorization` |
| FundamentalTheoremOfArithmetic, integer algorithms and primes | `Arithmetic.FormalDivision`, `Arithmetic.FormalBezout`, `Arithmetic.Primes`, `Arithmetic.IntegerFactorization` |
| FundamentalTheoremOfArithmetic, UFD and numerical uniqueness | [NumberTheory.FundamentalTheoremOfArithmetic](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v) |
| FermatLittleTheorem, decisions, counting and binary data | `Decisions`, `Arithmetic.LeastWitness`, `Arithmetic.BinaryNaturals`, `FiniteTypes`, `BinaryWords` |
| FermatLittleTheorem, groups, cosets, units and fields | `Algebra.Groups`, `Algebra.FiniteGroups`, `Algebra.Fields`, `Algebra.FiniteFields` |
| FermatLittleTheorem, ring maps and powers | `Algebra.CommutativeRings` |
| FermatLittleTheorem, congruence, set quotients, totients and prime fields | `Arithmetic.Residues`, `Arithmetic.PrimeResidues` |
| FermatLittleTheorem, Euler, both Fermat theorems and modular examples | [NumberTheory.FermatLittleTheorem](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v) |

Read `fundamental_theorem_of_arithmetic` after
`integers_are_a_unique_factorization_domain`. The other application gives
`fermat_little_nondivisible` and `fermat_little_theorem`. It needs the
Bézout algorithm independently of unique factorization. Neither application
is a prerequisite for rational arithmetic.

## From rings to fractions

[Algebra.Rings](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v) shares the carrier and
sethood witness of an additive abelian group and a multiplicative monoid.
Their operations and units have different projections. Multiplication in
`Ring` may be noncommutative. `underlying_ring` forgets commutativity.
`PositiveCone` supplies the strict comparison in
[OrderedRings](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/OrderedRings.v). Tightness and the
splitting law are separate from computational sign data.

For calculation import `Arithmetic.Integers`, `Arithmetic.Division` or
`Arithmetic.Polynomials`. [IntegerComparison](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v)
identifies the signed and formal representations. The comparison and the
Trocq graphs preserve the explicit maps. See the [arithmetic guide](https://github.com/hbshim/HoTTM/blob/main/docs/arithmetic.md).
`Arithmetic.OrderedIntegers` computes signs directly.

```coq
From HoTTM.Mathematics.Arithmetic Require Import RationalExtension Bisection.
Local Open Scope rational_scope.
Example mixed : 2 + (1 // 2) = 5 // 2 := refl _.
Example halves : 2 // 4 = 1 // 2.
Proof. apply (Rational.eq_fraction _ _).2. exact (refl _). Defined.
Example third : SqrtTwo.lower 3%nat = 11 // 8 := refl _.
```

`Rational.value` maps a signed numerator and a positive denominator into
the set quotient by cross multiplication. The mixed sum computes directly.
The halves example needs quotient equality. Integer digits retain the signed
reader and printer, with `Rational.of_integer` in a rational context.
Use `Rational.ratio` for a variable denominator with positive evidence.
`Rational.inverse` asks for evidence of nonzero value.
[RationalExtension](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalExtension.v) evaluates
a fraction after mapping its denominator to a unit. The ordered-field case
obtains those units by positivity. `rational_extension_unique` identifies
the underlying functions of ring maps extending the same integer map.
[Arithmetic.RationalMaps](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/RationalMaps.v)
adds `rational_extension_extends`, `RationalMaps.preserves`, `reflects`
and `injective`. A positive integral multiple is a sum of copies of the
element. Splitting a positive sum reflects positivity through the
denominator without deciding the sign of an arbitrary target element.

## Cuts, approximations and locators

[Dedekind](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Dedekind.v) uses inhabited, bounded,
downward closed, rounded and located lower cuts. `Dedekind.least` takes
mere inhabitation of the indexing type, a specified upper bound with proof
and locatedness of the union. `classical_location` discharges the latter
with excluded middle. [Cauchy](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Cauchy.v) takes the
image of regular enclosures under their strict rational lower bounds.
`Cauchy.limit` keeps the value independent of its name. Given a name,
`Cauchy.Approximation.lower` and `upper` are functions of positive
rational precision, with cross-precision coherence and strict width bound.

The [locator](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v) specification follows
Auke B. Booij, [Extensional constructive real analysis via locators](https://arxiv.org/abs/1805.06781v5),
*Mathematical Structures in Computer Science* 31 (2021), 64–88,
[doi:10.1017/S0960129520000171](https://doi.org/10.1017/S0960129520000171).
The proofs here are independent. A `Locator x` returns an actual left or
right answer to a rational gap. The two proofs can coexist in the overlap.
Locatedness of a cut gives only a truncated sum.

```coq
From HoTTM.Mathematics.Analysis Require Import SquareRootTwo LocatorSearch.
Local Open Scope rational_scope.
Definition gap12 : (1 // 1) < (2 // 1) :=
  RationalOrder.intro (Fractions.integral 1%Z) One.pt.
Example overlap : Locators.answer (SquareRootTwo.locator _ _ gap12) = 1%nat := refl _.
Example comparison : Cauchy.Real.Real ≃ Dedekind.Real.Real := LocatorSearch.comparison.
```

[RealComparison](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealComparison.v) embeds the
Cauchy line by keeping the strict lower bounds. It fixes rationals and
preserves and reflects both orders. Given a locator and a lower bound,
[LocatorSearch](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/LocatorSearch.v) tests gaps on a
grid of step ε/4. The first right answer and its predecessor give a bracket
of width at most ε/2. `Archimedean.beyond` proves termination.
`least_index` eliminates a mere search bound into a **unique** first
success. The same initial lower bound works for all precisions, so a
truncation enclosing the entire family suffices. `Locators.classical`
uses `Logic.lem` on a strict comparison. This gives the equivalence with
no countable choice hypothesis. `real_lines_equal` applies univalence
and `transported_lower` separately identifies the lower-bound predicate.

[Bisection](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bisection.v) exposes
`SqrtTwo.lower n`, `upper n`, `nested`, `nonnegative`, `squares` and
`exact_error`. The width is exactly 2⁻ⁿ. [DyadicPrecision](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/DyadicPrecision.v)
finds the first width below a requested tolerance. [SquareRootTwo](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v)
proves agreement with the cut formed from all lower endpoints.
Its locator computes without excluded middle or choice. The gaps (0,1),
(2,3) and (1,2) return left, right and right respectively. The real-number
client proves both inequalities in the last gap. From 1 with tolerance 1,
`LocatorSearch.refine_before` and successful test 2 give 5/4 and
112/64 = 7/4 by reduction. The width is 1/2. The theorem
`RealComparison.Interval.thin` certifies the strict error bound.
`refine_from` uses the general termination proof. The supplied success
index avoids evaluating a transported upper-bound proof.

A numerical client can request the dyadic state and read its signed
numerator and common denominator directly. It can round the two endpoints
outwards and add a separate rounding allowance to the exact width. Precision,
rounding mode and exceptional outcomes belong to such a conversion. The
exact embeddings and numeral scopes carry no rounding semantics. A general
cut has no supplied executable locator or choice of initial bound.

## Completion and field operations

[RegularCompletion](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RegularCompletion.v) needs
only the Cauchy construction. `dense` gives mere rational brackets at each
tolerance, `names` gives a mere simultaneous name, and `unique` identifies
the only value between all the endpoints of a regular name.
[Completeness](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Completeness.v) tests closeness
in both directions by shifting a rational lower-bound query. For every
positive tolerance `RealLimits.cauchy` requires a mere tail index valid
for all pairs of later terms. `complete` and `unique` give the Dedekind
limit and uniqueness. `error` reuses any supplied tail index for the same
tolerance. `cauchy_limit` uses the classical inverse to realize that limit
on the Cauchy line. The proof `cauchy_complete` sees only the resulting
lower bounds, so audit the construction itself as well.

Read [CutAddition](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutAddition.v) and
[CutProduct](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CutProduct.v) before
[SignedProduct](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SignedProduct.v).
`Differences.agree` reduces equality of additive maps to the nonnegative
cone. `RealRing.mul_nn` gives the product there. `RealOrder.strict` and
`weak` identify the ring orders with the cut orders. A reciprocal uses
a positive upper bound b on x and the rational test bq < 1.
[RealField](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealField.v) handles both signs and
[RealEmbedding](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v) supplies the
rational ring map.

[CauchyField](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/CauchyField.v) pulls this ordered
field back along `LocatorSearch.comparison`. The two carriers, rational
names and order tests were defined independently. The Cauchy field laws
here use the comparison. `hom` preserves zero, one, addition, negation
and multiplication. `compare_inverse` uses uniqueness of inverses.
`identification` is univalence at the comparison used for this field.
The `transport_*` lemmas separately identify the constants, operations,
rational inclusion and orders. They make no claim of uniqueness for
chosen names, brackets or locators.

[SquareRoot](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRoot.v) constructs the
nonnegative root from rational squares, with value zero below zero.
`RealRoot.square` requires a nonnegative input. The proof uses
`SquareDensity.dense` on a rational grid. [BisectionValue](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/BisectionValue.v)
identifies the bisection cut with this root and proves its square is two.

## Scalar laws

[Complex](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v) and
[Quaternions](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Quaternions.v) take a commutative
scalar ring. Read `ComplexNumbers.norm_product` and `Hamilton.norm_product`
before the two `norm_mul` proofs. Quaternion conjugation reverses products
and real scalars commute with every quaternion. The order laws prove
definiteness. Inversion additionally uses a scalar field and a nonzero
argument. `Hamilton.ij` and `Hamilton.ji` are proved identities over
general scalars. Projection of an embedded scalar computes by reflexivity.

[Norms](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v) takes the nonnegative root of
each squared norm. Both `ComplexNorm` and `QuaternionNorm` prove
`squared`, `definite`, `conjugate`, `product` and `triangle`.
[Polarization](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v) expresses the
cross term through the real part of the product with a conjugate.
The real part is bounded above by the norm.

```coq
From HoTTM.Mathematics Require Import NumberSystems.
Import NumberLine.
Example ij : (quaternion i * j = k)%quaternion := Hamilton.ij RealRing.ring.
Example ji : (j * quaternion i = -k)%quaternion := Hamilton.ji RealRing.ring.
Example tower (n : ℕ) : quaternion (complex (of_natural n)) =
  scalar (Dedekind.rational (Rational.of_integer (Integer.of_nat n))) := refl _.
```

## Assumptions and checking

The exact rational proofs and the constructive comparison use HoTTM’s
`ua`, `ua_counit` and `FreeEqualityGroupoid.mor`. The latter supplies the
quotient edge. `Logic.lem` also enters the unrestricted comparison, the
selection of signed parts, locatedness of the arithmetic cuts, the real
fields, the general root and the concrete norms. There is no added choice
principle. The executable locator has a separate assumption check from
the real field identity for its square.

Run `make -j8 all integration check-kernel` in the project environment.
The number system checks in [check-arithmetic.py](https://github.com/hbshim/HoTTM/blob/main/Tests/Integration/check-arithmetic.py)
distinguish closed proofs, the existing free equality groupoid and
univalence assumptions, and results that also use excluded middle.

For the [metric on the real line](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md#the-real-line-and-closed-error-bounds),
start with `Analysis.Precision`, `Analysis.Dedekind`, `Analysis.Cauchy`
and `Analysis.RealComparison`. Use `Analysis.Completeness` for the
numerical tail and error laws, `Analysis.RealOrder` for order
compatibility and `Analysis.Norms` for the two triangle inequalities.
The metric comparison preserves the same rational tolerance and
tail index. For just the topological constructions use a subject
import such as `HoTTM.Mathematics.Topology.Spaces`. The aggregate
`GeneralTopology` also imports the metric theory.
