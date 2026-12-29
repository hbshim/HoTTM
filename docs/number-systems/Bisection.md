# Certified bisection of the interval from 1 to 2

How many bisections are needed to enclose $\sqrt{2}$ within $1/100$? Seven suffice since $2^{-7}=1/128$. The decision at each step uses rational arithmetic. Constructing a real square root comes later.

## A calculation by hand

At step $k$, store a fraction $n/d$ with $d>0$. The interval is $[n/d,(n+1)/d]$. Its midpoint is $(2n+1)/(2d)$. If the midpoint squared is at most two, retain the right half. Otherwise retain the left. Both new intervals have the required form, with denominator $2d$.

| Step | Lower | Upper | Width |
| --- | --- | --- | --- |
| 0 | 1 | 2 | 1 |
| 1 | 2/2 | 3/2 | 1/2 |
| 2 | 5/4 | 6/4 | 1/4 |
| 3 | 11/8 | 12/8 | 1/8 |
| 4 | 22/16 | 23/16 | 1/16 |

```rocq
From HoTTM.Mathematics.Arithmetic Require Import Bisection.
Local Open Scope rational_scope.
Example left3 : SqrtTwo.lower 3%nat = 11 // 8 := refl _.
Example right4 : SqrtTwo.upper 4%nat = 23 // 16 := refl _.
Example left7 : SqrtTwo.lower 7%nat = 181 // 128 := refl _.
Example right7 : SqrtTwo.upper 7%nat = 182 // 128 := refl _.
```

The numerator test at step seven is especially transparent. One has $181^2=32761<32768=2\cdot128^2<33124=182^2$. This calculation checks a particular pair. The following laws handle *any* requested precision.

## Why the interval is certified

```rocq
Check SqrtTwo.nonnegative.
Check SqrtTwo.squares.
Check SqrtTwo.nested.
Example diameter (n : ℕ) :
  SqrtTwo.upper n - SqrtTwo.lower n = SqrtTwo.error n :=
  SqrtTwo.exact_error n.
Example within_budget (n : ℕ) :
  SqrtTwo.upper n - SqrtTwo.lower n ≤ SqrtTwo.error n :=
  SqrtTwo.error_bound n.
```

Write $l_k,u_k$ for the endpoints. The initial squares straddle two. Each comparison certifies the square of the endpoint that changes. The other endpoint keeps its proof. Nesting then propagates $0\le l_k$ from the initial bound. The two possible updates both halve the width, so induction gives $u_k-l_k=2^{-k}$. This width is a propositional identity for a variable $k$. No computation needs to unfold an unknown natural number.

## A numerical interface

Return the rational endpoints along with their certificates. For a rounded midpoint $y$ with a separately proved rounding error $\rho$, the triangle inequality gives $|y-\sqrt2|\le \rho+2^{-k-1}$ once the enclosure is interpreted over the reals. This estimate describes a future client. It does not supply floating-point arithmetic, a rounding rule or a conversion from an arbitrary cut. Outward rounding of the two endpoints would require two additional inequalities.

[Fraction arithmetic](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
