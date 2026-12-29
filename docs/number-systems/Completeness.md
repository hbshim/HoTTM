# From a Cauchy tail to a limit

Suppose a sequence is known to be Cauchy. How far out must we go before we can replace its terms by the limit? In this development, the same tail certificate works for both questions, at the same rational tolerance.

## A test using lower sets

Read $L_x(p)$ as $p<x$. The predicate `within e x y` is the one-sided test
$$
\prod_{p:\mathbb Q} L_x(p+e)\to L_y(p).
$$
Intuitively, $x$ exceeds $y$ by at most $e$. Swapping the arguments gives the other inequality. Both directions together give `close_at`. Each test refers only to rational shifts. This is useful before addition of two arbitrary reals is available.

```rocq
From HoTTM.Mathematics.Analysis Require Import Completeness.
Import RealLimits.
Section Tail.
  Context (f : ℕ → Dedekind.Real.Real) (c : cauchy f).
  Definition x := limit f c.
  Example tends : converges f x := complete f c.
  Example reuse (e : RationalScale.E) (n : ℕ) (t : tail f e n)
                (i : ℕ) (h : nat_le n i) : close_at e (f i) x :=
    error f c t i h.
  Example determined (y : Dedekind.Real.Real) (k : converges f y) :
    x = y := unique f x y tends k.
End Tail.
```

The parameter `c` supplies *mere* existence of a tail for each $e$. It cannot be run to produce a natural number in general. In `reuse` the caller supplies a particular $n$ and its tail proof. The conclusion concerns every index $i\ge n$. This is how a computation that already knows a modulus retains it.

## Why the lower set needs room

Declare $p$ to belong to the limit cut when some rational $q>p$ eventually lies below every term. Requiring the gap $p<q$ ensures roundedness. Consider the sequence $1/(n+1)$ tending to zero. Zero itself lies below every term. Using eventual membership alone would put zero in its own strict lower set. There is no positive rational $q$ that works eventually, so the rounded test excludes zero.

For one direction of the error bound, suppose $p+e$ lies below a term in the tail. Round upwards inside that term's lower set, then subtract $e$. The resulting rational is still strictly above $p$ and, by the tail condition, lies below all terms of that tail. For the reverse direction, take a witness for eventual membership and an index beyond both its threshold and the Cauchy threshold. The tail condition at that index gives the required bound. This explains why neither direction needs to double the tolerance.

## Moving the result to the other line

```rocq
Check RealLimits.comparison_sequence.
Check RealLimits.cauchy_limit.
Check RealLimits.cauchy_complete.
Print Assumptions RealLimits.complete.
Print Assumptions RealLimits.unique.
Print Assumptions RealLimits.cauchy_limit.
Print Assumptions RealLimits.cauchy_complete.
```

Here convergence on the Cauchy presentation is tested on its image under `RealComparison.compare`. The return map `LocatorSearch.to_cauchy` uses the classical comparison. Inspect the limit construction itself as well as the convergence proof. In this client only the third assumptions printout, for `cauchy_limit`, lists `lem`. The lower subset of the returned real reduces to the cut already constructed. Its convergence proof can therefore omit the classical proof that the subset is realizable.

[Comparing the two lines](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md) · [Dedekind cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
