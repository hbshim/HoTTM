# Multiplication from positive witnesses

There is a trap in copying the formula for [sums](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Addition.md). Two very negative rationals below two positive numbers can have a product larger than either input, even when the intended product is small. For nonnegative factors require both rational witnesses to be positive.

For given cuts $x,y$, include $q$ if $q<0$ or if there merely exist $0<a<x$ and $0<b<y$ with $q\le ab$. The first alternative matters. When one factor is zero there is no positive witness for that factor. The remaining lower set is exactly the set of negative rationals.

```rocq
From HoTTM.Mathematics.Analysis Require Import CutProduct.
Import CutAddition PositiveProduct.
Section Cone.
  Context (x y : Dedekind.Real.Real).
  Example vanish : PositiveProduct.mul x zero = zero :=
    PositiveProduct.mul_zero x.
  Example unit_at (s : nonnegative x) : PositiveProduct.mul x one = x :=
    PositiveProduct.mul_one x s.
  Example twice (s : nonnegative x) (t : nonnegative y) :
    PositiveProduct.mul x (add y y) =
    add (PositiveProduct.mul x y) (PositiveProduct.mul x y) :=
    PositiveProduct.distrib x y y s t t.
End Cone.
Check PositiveProduct.assoc.
Print Assumptions PositiveProduct.distrib.
```

The type of `PositiveProduct.mul` accepts two cuts without requiring nonnegativity. The unit law tells us where it has the intended meaning. For a negative input there are no strictly positive lower witnesses. Multiplication by one with that auxiliary operation would give zero. This is why clients need a separate extension for signed arguments.

To see the role of ordered rational arithmetic in distributivity, consider two positive witnesses for the first factor in the sum $xy+xz$. Both lie below $x$. Replacing them with the larger one can only increase the two rational products, so one common witness suffices for $x(y+z)$. Zero factors must also be covered. A proof restricted to strictly positive arguments would miss those cases.

[Product declarations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/CutProduct.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)

## Signed arguments by additivity

For an additive map $f$ defined on nonnegative cuts there is only one possible value of the extension on a difference. It must send $a-b$ to $f(a)-f(b)$. Why is that value independent of the representation? If $a-b=c-d$, the balancing identity gives $a+d=c+b$. These are sums inside the cone. Apply $f$, expand by additivity and balance once more. This proves $f(a)-f(b)=f(c)-f(d)$.

`Differences.split` gives a difference representation of a cut. Its sign split uses classical logic. The proof `Differences.extend_sub` lets us use any convenient representation in a calculation, without computing the particular one chosen by `split`.

```rocq
From HoTTM.Mathematics.Analysis Require Import SignedProduct.
Section Signed.
  Context (x y z : Dedekind.Real.Real).
  Example unit_everywhere :
    RealRing.mul x CutAddition.one = x := RealRing.mul_one x.
  Example expand_first :
    RealRing.mul (CutAddition.add x y) z =
    CutAddition.add (RealRing.mul x z) (RealRing.mul y z) :=
    RealRing.left_add z x y.
  Example agrees (a : nonnegative x) (b : nonnegative y) :
    RealRing.mul x y = PositiveProduct.mul x y :=
    RealRing.mul_nn x y a b.
End Signed.
Check Differences.extend_sub.
Check Differences.agree.
Check RealRing.ring.
Print Assumptions RealRing.ring.
```

Extend a row of the original product in its second variable. Then hold that extended argument fixed and extend the column in the first variable. The two additivity proofs yield distributivity. To prove associativity, compare $(xy)z$ and $x(yz)$ as functions of $x$ with $y,z$ fixed. Each side is additive in $x$. By `Differences.agree` it suffices to compare them on nonnegative $x$. Repeat for $y$ and $z$, where the same argument now reduces the result to the original cone theorem. One does not have to enumerate eight sign patterns.

[Difference maps](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/CutDifferences.md) · [Signed product](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/SignedProduct.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
