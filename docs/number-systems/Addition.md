# Adding two cuts

Rational addition can be tested through lower bounds. Given $a<x$ and $b<y$, we know $a+b<x+y$. Conversely, if $p<x+y$, there is room to approximate $x$ and $y$ from below while keeping $p\le a+b$. This suggests defining the lower set of the sum by
$$
 L_{x+y}(p)=\left\|\sum_{a,b:\mathbb Q} L_x(a)\times L_y(b)\times(p\le a+b)\right\|.
$$
The non-strict final comparison is deliberate. If we already know two lower bounds, we can present their sum directly without finding a slightly smaller rational first. The cut is still rounded because either witness can be raised inside its own lower set.

```rocq
From HoTTM.Mathematics.Analysis Require Import CutAddition.
Import CutAddition.
Section Sums.
  Context (x y : Dedekind.Real.Real).
  Example remove_second : add (add x y) (neg y) = x.
  Proof.
    rewrite (add_assoc x y (neg y)).
    rewrite (add_neg y).
    exact (add_zero x).
  Defined.
  Example reflected : neg (neg x) = x := involution x.
End Sums.
Check CutAddition.rational_add.
About CutAddition.rational_neg.
Print Assumptions CutAddition.add.
Print Assumptions CutAddition.add_neg.
```

Negation is defined by $L_{-x}(p)=U_x(-p)$. A rational belonging to the sum of $x$ and $-x$ is bounded by a lower bound of $x$ minus an upper bound of $x$, hence is negative. For the converse, suppose $p<0$. Enclose $x$ in a rational interval of width less than $-p$. Its lower endpoint and the negative of its upper endpoint now witness membership of $p$ in the sum. The two inclusions give an equality of cuts.

The comparisons `rational_add` and `rational_neg` let a client compute in the rationals and then map into the real line. These equalities are proved laws. In this construction `CutAddition.cut` uses excluded middle to provide locatedness. The formula for the lower set remains explicit.

[Dedekind cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Sequential limits](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Completeness.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
