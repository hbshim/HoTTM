# What a locator tells a program

Pick $q<r$. For a given real $x$ either $q<x$ or $x<r$. If $q<x<r$, both assertions are true. How does a program find out which endpoint it may discard?

## One gap, two answers

A locator is additional data on a real. With $\iota$ the rational embedding, its type is
$$
\prod_{q,r:\mathbb Q}(q<r)\to
  ((\iota q<x)+(x<\iota r)).
$$
The plus sign denotes a sum with an observable constructor. Locatedness can give a *truncated* sum, from which an arbitrary branch tag cannot be extracted. Keeping the locator separate means equality of the underlying reals does not require equality of their branch choices.

The mathematical idea and terminology come from Auke B. Booij, [Extensional constructive real analysis via locators](https://arxiv.org/abs/1805.06781v5), sections 3.1 and 3.6, *Mathematical Structures in Computer Science* 31 (2021), 64–88, [journal article](https://doi.org/10.1017/S0960129520000171). The implementation and proofs use HoTTM's own order and cut interfaces.

```rocq
From HoTTM.Mathematics.Analysis Require Import Locators.
Local Open Scope rational_scope.
Definition gap12 : (1 // 1) < (2 // 1) :=
  RationalOrder.intro (Fractions.integral 1%Z) One.pt.
Example overlap :
  Locators.answer (Locators.rational_locator (3 // 2) _ _ gap12) = 0%nat :=
  refl _.
Example endpoint :
  Locators.answer (Locators.rational_locator (1 // 1) _ _ gap12) = 1%nat :=
  refl _.
Print Assumptions Locators.rational_locator.
Print Assumptions Locators.classical.
```

The tag `0` records the left injection. The tag `1` records the right one. For $x=3/2$ the rational locator answers $1<x$, although $x<2$ also holds. For $x=1$ the left inequality is false. Only the right branch is possible. The two proofs by reflexivity depend on a rational decision procedure. A proof about a tag alone would lose the certificate, so pass the original sum to an algorithm that refines bounds.

## The classical construction

`Locators.classical x` asks excluded middle about the strict comparison $\iota q<x$. A positive answer supplies the first injection. If the comparison fails, $q$ cannot belong to the lower side of $x$. Since $q<r$, that excluded rational witnesses the upper side at $r$. The second injection follows. This is a construction of a function in the theory. Its case split on `lem` supplies no reduction rule for a closed numerical input.

Compare the two assumption lists. The first uses the project's quotient and univalence infrastructure. The second adds `lem`. This comparison alone says nothing about choice in a proof that *all* cuts admit Cauchy representatives.

## A branch that computes at the square root of two

For a gap $q<r$, ask the [nested bisection](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) for an interval $[l,u]$ of width strictly less than $r-q$. Compare the two rationals $q$ and $l$. If $q<l$, return the left injection. Otherwise $u<l+(r-q)\le r$, which gives the right injection. This decision uses rational arithmetic. The proof that the bisection eventually reaches the requested width is in [DyadicPrecision](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/DyadicPrecision.md).

```rocq
From HoTTM.Mathematics.Analysis Require Import SquareRootTwo LocatorSearch.
Definition gap01 : (0 // 1) < (1 // 1) :=
  RationalOrder.intro (Fractions.integral 1%Z) One.pt.
Definition gap23 : (2 // 1) < (3 // 1) :=
  RationalOrder.intro (Fractions.integral 1%Z) One.pt.
Example below :
  Locators.answer (SquareRootTwo.locator _ _ gap01) = 0%nat := refl _.
Example above :
  Locators.answer (SquareRootTwo.locator _ _ gap23) = 1%nat := refl _.
Example inside :
  Locators.answer (SquareRootTwo.locator _ _ gap12) = 1%nat := refl _.
Eval lazy in Locators.answer (SquareRootTwo.locator _ _ gap12).
Example steps : SquareRootTwo.index RationalScale.unit = 1%nat := refl _.
Example same :
  RealComparison.compare SquareRootTwo.cauchy = SquareRootTwo.dedekind :=
  SquareRootTwo.comparison.
Print Assumptions SquareRootTwo.locator.
```

The displayed answer is $1$, selecting the upper witness even though both answers are valid. Use lazy reduction when only the branch is wanted. The witness and its transport can be expensive to evaluate eagerly.

Why did the last gap give the right answer? The initial interval $[1,2]$ has width exactly one. The first bisection gives $[1,3/2]$, which is narrow enough. Now $q=l=1$, so the test $q<l$ fails. At the next bisection $l=5/4$, showing that the other answer would also have been correct. This is a particularly useful test for implementations that silently assume uniqueness.

`SquareRootTwo.agreement` identifies the lower set of the precision-indexed approximation with the cut of rationals below some bisection lower endpoint. Its two inclusions use coherence across different stages and the width bound. The locator constructs the sum first and transports the proof inside each branch across the comparison. This placement keeps the tag reducible even when the proof identifying the real presentations does not reduce to reflexivity.

## Turn a locator into an error certificate

Given $a<x$ and a tolerance $\varepsilon>0$, put $t_n=a+n\varepsilon/4$. Query successive gaps $(t_n,t_{n+1})$. At the first right answer we have $x<t_{n+1}$. If $n>0$, the previous left answer gives $t_{n-1}<x$. At $n=0$ use $a<x$ instead. Thus the width is at most $\varepsilon/2$. No monotonicity of the branch tags is required.

```rocq
Definition start : Dedekind.Real.lower SquareRootTwo.dedekind (1 // 1).
Proof.
  apply ptr. exists 2%nat.
  exact (RationalOrder.intro (Fraction.Build_Fraction 1%Z 4%Z One.pt) One.pt).
Defined.
Definition bracket := LocatorSearch.refine_before _ SquareRootTwo.locator
  (1 // 1) RationalScale.unit start 2%nat (refl 1%nat).
Example left_end : RealComparison.Interval.lower bracket = 5 // 4 := refl _.
Example right_end : RealComparison.Interval.upper bracket = 112 // 64 := refl _.
Example reduced : RealComparison.Interval.upper bracket = 7 // 4.
Proof. apply (Rational.eq_fraction _ _).2. exact (refl _). Defined.
Example error :
  RealComparison.Interval.upper bracket < RealComparison.Interval.lower bracket + Rational.one :=
  RealComparison.Interval.thin bracket.
Check RealComparison.Interval.left bracket.
Check RealComparison.Interval.right bracket.
Print Assumptions LocatorSearch.refine_from.
```

Here `2%nat` gives a known successful test. Its proof is checked by reflexivity. The search can therefore run without unfolding a general existence proof. The stored endpoint is $112/64$. The quotient law reduces it to $7/4$. The midpoint $3/2$ then has absolute error less than $1/4$ by the strict endpoint bounds. The displayed Rocq error certificate concerns the bracket width, not a floating-point evaluation.

When there is no known successful index, `refine_from` uses termination from an upper bound and the Archimedean property. The next chapter explains how the same search gives a [comparison without countable choice](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md#obtaining-the-whole-family).

[Dedekind cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Cauchy names](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cauchy.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
