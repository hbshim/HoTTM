# A Cauchy name and the real it represents

A measurement procedure can be called repeatedly at different precisions. Merely knowing that *some* procedure exists is a different kind of information. This distinction is visible in the two types `Cauchy.Approximation.Approximation` and `Cauchy.Real.Real`.

## Coherence at different precisions

A name assigns an interval $[l_e,u_e]$ to each positive rational tolerance $e$. It has two obligations.

- Thinness gives $u_e<l_e+e$.
- Coherence gives $l_i\le u_j$ for **every pair** $i,j$.

Thinness alone would allow small, mutually disjoint intervals around different numbers. Coherence rules that out. It does not require the caller to have queried larger tolerances first.

```rocq
From HoTTM.Mathematics.Analysis Require Import Cauchy.
Check Cauchy.Approximation.coherent.
Check Cauchy.Approximation.thin.
Check Cauchy.lower_bound.
Check Cauchy.upper_bound.
Example constant_name (q : RationalScale.Q) :
  Cauchy.limit (Cauchy.constant q) = Cauchy.rational q := refl _.
```

The constant name always returns $[q,q]$. Reflexivity gives coherence. Positivity of the requested tolerance proves $q<q+e$. The example computes because the rational inclusion is defined using exactly this name.

## What is forgotten?

For a name $a$ retain just the lower subset
$$
L_a(q)=\left\Vert\sum_e q<l_e\right\Vert .
$$
Every $l_i$ gives a lower bound in the order on reals. To see that $u_j$ is an upper bound, take a witness $q<l_i$ inside the proposition being proved. Coherence gives $l_i\le u_j$, hence $q<u_j$. This is why two independent indices occur in the interface.

```rocq
Check Cauchy.Real.witness.
Check Cauchy.ext.
Check Cauchy.upper_excludes.
Print Assumptions Cauchy.upper_bound.
```

`Cauchy.limit` stores the subset and merely the existence of a name for it. To identify two reals, show equality of their lower subsets and apply `Cauchy.ext`. Supplying an algorithm that returns endpoints for an arbitrary real would need a further argument. For numerical work, keep the name as well as its image.

The parallel [Dedekind construction](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) begins directly with a lower subset and its laws. A comparison must construct those laws from a name in one direction and establish realizability of a cut in the other. Surjectivity and extraction of an executable name must be audited separately.

## Recovering a limit from bounds

Suppose a candidate $x$ lies in every interval supplied by a name $a$. To prove $x=\lim a$, take any rational $p<x$. Roundedness gives a rational $q$ strictly between them. Ask for an interval of width less than $q-p$. Since the upper endpoint is at least $x$, the lower endpoint exceeds $p$. This proves membership in the lower set of the limit. The converse follows from the lower bound at each precision.

```rocq
From HoTTM.Mathematics.Analysis Require Import RegularCompletion.
Example same_limit (a : Cauchy.Approximation.Approximation) (x : Cauchy.Real.Real)
    (bounds : RegularCompletion.represents a x) :
    Cauchy.limit a = x :=
  RegularCompletion.unique a x bounds.
Check RegularCompletion.encloses.
Check RegularCompletion.dense.
Print Assumptions RegularCompletion.unique.
```

For a positive rational tolerance $e$, density asserts the mere existence of $q$ such that $q\le x\le q+e$. To compute endpoints, retain an explicit name or use a locator. This argument does not require the comparison with Dedekind cuts.

[Locators](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
