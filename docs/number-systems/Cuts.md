# A real number from its lower rationals

For a rational $a$, the set $L_a=\{q\in\mathbb Q:q<a\}$ determines $a$. Its complement includes $a$ itself. If we used that complement as the *strict* upper side, the same rational could simultaneously be the value of the cut and count as strictly above it. There is a useful correction.

## Why there is a gap in the definition

For a lower set $L$ define
$$
U(q)\;\equiv\;\left\Vert\sum_{r:\mathbb Q}(r<q)\times\neg L(r)\right\Vert .
$$
The truncation expresses existence. For $L_a$ and $a<q$ one can take $r=a$. Conversely, from $r<q$ and $\neg(r<a)$ it follows that $a<q$. The strict upper side is open because a rational strictly between $r$ and $q$ still has the same witness. This argument requires no choice of one witness for every upper rational.

```rocq
From HoTTM.Mathematics.Analysis Require Import Dedekind.
Local Open Scope rational_scope.
Check Dedekind.Real.lower.
Check Dedekind.Real.locate.
Check Dedekind.separated.
Example reflects (a b : ℚ)
    (h : Dedekind.le (Dedekind.rational a) (Dedekind.rational b)) :
    a ≤ b :=
  (Dedekind.rational_order a b).1 h.
Example injects (a b : ℚ)
    (h : Dedekind.rational a = Dedekind.rational b) : a = b :=
  Dedekind.rational_injective a b h.
```

To construct a `Dedekind.Real.Real` give a lower subset, evidence of inhabitation and a bound, downward closure, roundedness and locatedness. Roundedness says that every member has a larger member. Locatedness supplies, for $p<q$, the mere disjunction $L(p)\lor U(q)$. It does not decide $L(p)$. The weak order is inclusion of lower sets, so proving both inclusions and applying `Dedekind.ext` is often easier than comparing the bundled data.

## When is a union a supremum?

Take a family $(x_i)_{i:I}$. The natural candidate has lower set $L(q)=\|\sum_i L_{x_i}(q)\|$. A merely inhabited index type suffices for inhabitation. An upper bound for the family gives a bound for the union. Downward closure and roundedness follow inside a truncation, using the corresponding properties of the member that supplied $q$.

Locatedness is different. Finding an $i$ whose cut admits $p$ suffices for one branch. Failure to find such an $i$ by searching does not prove that none exists. Make the missing premise explicit.

```rocq
Section BoundedFamily.
  Context {I : Type} (x : I → Dedekind.Real.Real).
  Context (some : PropTrunc I) (b : Dedekind.Real.Real)
          (bound : Dedekind.upper_bound x b)
          (loc : Dedekind.located (Dedekind.union x)).
  Definition candidate := Dedekind.supremum x some b bound loc.
  Example above : Dedekind.upper_bound x candidate :=
    (Dedekind.least x some b bound loc).1.
  Example below (z : Dedekind.Real.Real) (h : Dedekind.upper_bound x z) :
    Dedekind.le candidate z :=
    (Dedekind.least x some b bound loc).2 z h.
End BoundedFamily.
Print Assumptions Dedekind.least.
Print Assumptions Dedekind.classical_location.
```

The first projection is union introduction. The second applies the elimination rule for a union to each candidate upper bound. `Dedekind.classical_location` uses the project's excluded-middle principle `lem` to decide the proposition that $p$ belongs to the union. In the negative branch $p$ itself witnesses the strict upper side at $q$. This use of classical logic belongs to that sufficient condition. It is absent from the argument by union with an explicit location hypothesis.

[Certified approximation](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Bisection.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
