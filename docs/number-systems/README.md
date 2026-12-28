# Number systems in HoTTM

[Short guide](../number-systems.md) · [Find a declaration](Index.md) · [Find an old name](Moves.md)

Start with a calculation. The same rational number has many fraction presentations. Which equalities can the kernel see by reduction, and which need a proof?

```rocq
From HoTTM.Mathematics.Arithmetic Require Import Rationals.
Local Open Scope rational_scope.

Example mixed : 2 + (1 // 2) = 5 // 2 := refl _.
Example halves : 2 // 4 = 1 // 2.
Proof.
  apply (Rational.eq_fraction _ _).2.
  exact (refl _).
Defined.
```

In the first line, addition produces the displayed fraction. In the second, the goal concerns two points of a quotient. The backward implication of `Rational.eq_fraction` changes it to $2\cdot2=1\cdot4$ in the signed integers. Now reflection by `refl` suffices. Try replacing the second proof by `refl _` alone to see where the quotient matters.

## Reading order

Each chapter starts a fresh Rocq session. Evaluate its Rocq blocks from top to bottom. Imports are relative to the HoTTM load path. The arithmetic developments are experimental.

| Question | Start here |
| --- | --- |
| How do I mix real, complex and quaternion expressions? | [Conversions and scopes](Tower.md) |
| How can addition and multiplication share a carrier but have different units? | [One set with two operations](Algebra.md) |
| Which integer representation should a computation use? | [Computing with integers](Integers.md), then [polynomials and transfer](../arithmetic.md) |
| How does an integer map determine a map on fractions? | [Rationals and extension](Rationals.md) |
| How can a program enclose a root before constructing a real line? | [Certified bisection](Bisection.md) |
| Which families of cuts have a least upper bound? | [Dedekind cuts](Cuts.md) |
| How do I use a precision request or observe a branch? | [Cauchy names](Cauchy.md) and [locators](Locators.md) |
| When does the comparison have an inverse? | [Comparing the two lines](Comparison.md), then [transporting arithmetic](Comparison.md#Comparing%20the%20field%20operations) |
| What does a known tail bound tell me about a limit? | [Sequential completeness](Completeness.md) |
| How does a sum act on rational cuts? | [Addition and negation](Addition.md), then [multiplication](Multiplication.md) |
| When can I divide by a cut? | [The ordered field of cuts](Field.md) |
| Which direction needs a sign hypothesis? | [Square roots](Roots.md) |
| What does complex inversion require? | [Complex arithmetic](Complex.md) |
| Why do the products $ij$ and $ji$ differ? | [Hamilton arithmetic](Quaternions.md) |
| How do the two triangle inequalities follow? | [Ordinary norms](Norms.md) |
| Where did the two number-theory files go? | [Prime factors and finite fields](Applications.md) |
| Which file defines a name or a generated projection? | [Subject index](Index.md) |

## Dependencies and notation

Read arrows as mathematical dependencies. Signed arithmetic and formal differences meet at the comparison map. The applications are endpoints. One can work on fractions without loading a proof of unique factorization or Fermat's theorem.

- Natural arithmetic → formal differences → prime divisibility → integer factorization → the factorization theorem.
- Finite sets and groups → finite fields, together with integer residues → Euler and Fermat.
- Signed integers and comparison → ordered integers → fractions → $\mathbb Q$ → rational intervals and approximations.
- Rational approximations supply data for the Cauchy and Dedekind constructions. Comparing the two requires attention to how the approximations are obtained. Complex and quaternion arithmetic are parameterized by the base ring and its additional laws.

Use `%nat` for a precision or index, `%Z` for a signed integer and `%Q` for a rational expression. Open `rational_scope` locally for `//` and rational infix operations. Use `%diff` with `⊕` and `⊗` for formal differences. Displayed mathematics suppresses the distinction between a fraction record, a point of the quotient and a numeral coerced into that quotient. Rocq exposes all three.

## What is proved here?

The comparison embeds the Cauchy presentation in the Dedekind presentation and fixes rational points. A locator gives a way to recover a whole family of approximations. For arbitrary cuts, excluded middle supplies a locator and gives an equivalence without a countable choice axiom. The locator at $\sqrt 2$ computes without excluded middle. Try [the three gaps](Locators.md#A%20branch%20that%20computes%20at%20the%20square%20root%20of%20two) to see the distinction.

The limit theorem for sequences of cuts preserves a supplied tail bound. For sequences on the Cauchy presentation the construction uses the classical inverse. The Dedekind line carries an ordered field. The [field examples](Field.md#Instantiating%20the%20two%20algebras) specialize complex division and both quaternion inverse laws to this carrier. The complex and quaternion inverse laws work over a supplied ordered field. The squared norms used in these examples require no general square-root operation.

The [metric chapter](../general-topology/metrics.md) uses the real line and the same rational error bounds to compare distances and neighborhoods. The bisection chapter describes a future rounded client. All arithmetic used in the checked computations is exact.

## Replaying the examples

In the project development environment, build the indicated mathematical imports with `make all`. Run `python3 docs/number-systems/check.py` for a fresh client per chapter and `python3 docs/number-systems/index.py` for the subject index. The latter uses the project's mathematical reference reader on the selected modules. Details such as local notations and generated projections are indexed in their defining modules.
