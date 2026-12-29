# Taking a nonnegative square root

The [bisection algorithm](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) returns rational endpoints for a particular root. The field construction asks a different question. Given an arbitrary cut $x$, which rationals belong to the lower set of $\sqrt{x}$?

Include every negative rational. For any other $q$ require a positive rational $a$ with $q<a$ and $a^2<x$. The strict gap supplies roundedness. For negative $x$ the second alternative is impossible, so the definition returns zero there. This convention makes the function total. Its specification still records the sign hypotheses.

```rocq
From HoTTM.Mathematics.Analysis Require Import SquareRoot.
Import RealRoot.
Example square_after_root : ∏ x, PositiveProduct.nonnegative x →
  RealRing.mul (sqrt x) (sqrt x) = x := RealRoot.square.
Example root_after_square : ∏ x, PositiveProduct.nonnegative x →
  sqrt (RealRing.mul x x) = x := RealRoot.of_square.
About RealRoot.nonnegative.
About RealRoot.multiplicative.
About SquareDensity.dense.
Print Assumptions RealRoot.square.
```

Why do *both* equations have hypotheses? In the first, the left side is a square and cannot represent a negative input. In the second, the left side is the nonnegative root. Taking $x=-1$ would give $1=-1$ if the hypothesis were dropped.

## A rational step in the proof

To recover the original cut after squaring, a positive rational strictly inside the cut needs room for a slightly larger rational square. Round the given rational upwards inside the cut. The [density lemma](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/SquareDensity.md#squaredensitydense) supplies a positive rational whose square lies in the resulting interval. This argument never assumes that the given rational itself has a rational square root.

The proof of multiplicativity takes nonnegative $x,y$. The product $\sqrt{x}\sqrt{y}$ is nonnegative and its square is $xy$. Apply the second identity to this product and simplify the two squares by the first identity.

[Field of cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md) · [Bisection](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)

## Which real did bisection produce?

The executable locator uses the real represented by the nested bisection intervals. To identify this real with the field's nonnegative square root, compare their lower sets.

* If $q<l_n$ and $q\ge0$, the midpoint of $q$ and $l_n$ is positive and its square is strictly below two. This gives membership in the square-root cut. Negative $q$ are included automatically.
* In the other direction take $q<a$ with $a>0$ and $a^2<2$. Choose a stage of width less than $a-q$. Because $u_n^2\ge 2$ and $u_n>0$, we have $a<u_n$. The width bound gives $q<l_n$. A negative $q$ already lies below the initial lower endpoint.

```rocq
From HoTTM.Mathematics.Analysis Require Import BisectionValue.
Local Opaque RationalScale.line RealRing.mul.
Example same_value :
  SquareRootTwo.dedekind = RealRoot.sqrt (Dedekind.rational SquareRootTwo.two) :=
  BisectionValue.identifies.
Example squared_value :
  RealRing.mul SquareRootTwo.dedekind SquareRootTwo.dedekind =
    Dedekind.rational SquareRootTwo.two := BisectionValue.square.
About BisectionValue.positive_root.
Print Assumptions SquareRootTwo.locator.
Print Assumptions BisectionValue.square.
```

The second result requires the real multiplication laws. The [branch calculation](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) can use the rational endpoints alone. This is why it is useful to inspect the two assumptions lists separately.

[Ordinary norms](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
