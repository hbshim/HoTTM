# Comparing names and cuts

The key observation is that both constructions already expose a lower subset of the rationals. A map from the Cauchy line to the Dedekind line can keep this subset literally unchanged. What needs constructing is the evidence for the cut laws.

## A name gives a decision

Given a name and $p<q$, request an enclosure of width strictly less than $q-p$. If $p$ is below the lower endpoint, then $p$ belongs to the induced lower set. Otherwise the lower endpoint is at most $p$, hence the upper endpoint is strictly below $q$. Coherence excludes that upper endpoint from the lower set. This witnesses the upper side at $q$.

```rocq
From HoTTM.Mathematics.Analysis Require Import RealComparison.
Check RealComparison.decide.
Check RealComparison.locator.
Example commutes (q : RationalScale.Q) :
  RealComparison.compare (Cauchy.rational q) = Dedekind.rational q :=
  RealComparison.rational q.
Example reflects_equality (x y : Cauchy.Real.Real)
    (e : RealComparison.compare x = RealComparison.compare y) : x = y :=
  RealComparison.injective x y e.
Check RealComparison.order.
```

`RealComparison.locator` takes an actual name. By contrast, `compare` takes a real, which retains only *mere* realizability of its lower subset. In the latter case the construction eliminates the truncation into the proposition-valued laws of the cut. Extracting a branch tag at this point would require more information.

## An inverse from a family of intervals

`RealComparison.supplies x` asks for an interval at every positive precision, with lower endpoint on the lower side and upper endpoint on the upper side of $x$. Every lower endpoint is below every upper endpoint by separation of the cut. This gives coherence even when the intervals were obtained independently. To show the resulting name recovers the cut, use downward closure for one inclusion. For the other, round a member $p$ up to another member $q$ and use the interval supplied at precision $q-p$.

```rocq
Section Recovery.
  Context (h : ∏ x, PropTrunc (RealComparison.supplies x)).
  Example back (x : Dedekind.Real.Real) :
    RealComparison.compare (RealComparison.inverse x (h x)) = x :=
    RealComparison.inverse_law x (h x).
  Definition compare_lines := RealComparison.equivalence h.
  Definition identify_carriers := RealComparison.carrier_eq h.
  Check RealComparison.lower_transport h.
End Recovery.
Print Assumptions RealComparison.equivalence.
Print Assumptions RealComparison.carrier_eq.
```

Mind the order of the quantifiers. A term of $\prod_x\|\prod_e I(x,e)\|$ gives mere existence of a whole family for each cut. A term of $\prod_x\prod_e\|I(x,e)\|$ gives only pointwise mere existence. The first is sufficient for `inverse` because its lower set is already specified and only the witness of realizability is missing. `Print Assumptions` does not display premises bound in the theorem type. Read the parameter `h` as carefully as the list of axioms.

The equivalence gives explicit maps and inverse laws. Univalence then identifies the two carriers. `lower_transport` checks the effect on the lower-set map. A claim about addition or multiplication would require proofs for the corresponding operations. Neither carrier equality nor the order result on its own gives those proofs.

## Obtaining the whole family

Suppose first that a locator is supplied. The cut merely has a lower member $a$. Work inside the target proposition $\|\prod_e I(x,e)\|$ and fix such an $a$ once. For each $e$, use the [grid search](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md#turn-a-locator-into-an-error-certificate) starting from that same $a$. The test “the returned tag equals one” is decidable, even if there is no decision procedure for $x<r$. Beyond any upper bound a left answer is impossible. This proves mere termination.

The least successful index is unique. A least-witness operation for a decidable predicate on the naturals can therefore use the truncated termination proof. Its output and the preceding tag give an interval for each $e$. Intervals at unrelated precisions are compatible because each lower endpoint lies below $x$ and each upper endpoint lies above it. The whole function is constructed before its existence is truncated. No choice of a witness from each of countably many arbitrary inhabited types occurs.

```rocq
From HoTTM.Mathematics.Analysis Require Import LocatorSearch.
Check LocatorSearch.brackets.
Check LocatorSearch.classical_brackets.
Example equivalent_lines : Cauchy.Real.Real ≃ Dedekind.Real.Real :=
  LocatorSearch.comparison.
Example recover_cut (x : Dedekind.Real.Real) :
  RealComparison.compare (LocatorSearch.to_cauchy x) = x :=
  RealComparison.inverse_law x (LocatorSearch.classical_brackets x).
Check LocatorSearch.real_lines_equal.
Check LocatorSearch.transported_lower.
Print Assumptions LocatorSearch.brackets.
Print Assumptions LocatorSearch.comparison.
Print Assumptions LocatorSearch.transported_lower.
```

`LocatorSearch.brackets` takes the locator as a parameter. `classical_brackets` supplies one using `Logic.lem`. Thus the general equivalence here is classical, whereas passing a particular executable locator to the search can give actual reductions. Neither line has to be assumed complete for this argument. Its conclusion is about these two definitions of real number. It does not show that excluded middle is necessary.

[Cauchy names](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cauchy.md) · [Locators](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
## Comparing the field operations

There are two ways to multiply Cauchy values in a proof. One can multiply them on their own line and compare the result, or compare the operands first and multiply the cuts. Let $e$ be the explicit equivalence and $g$ its inverse. For the Cauchy field the definition is
$$
x\cdot_C y=g(e(x)\cdot_D e(y)).
$$
The proof that the two computations agree uses the inverse law $e(g(z))=z$. This explains two features of the interface. The comparison theorem is a proved equality. The definition of the field on values uses the classical inverse, even though evaluating a supplied name at a positive precision need not do so.

```rocq
From HoTTM.Mathematics.Analysis Require Import CauchyField.
Section Products.
  Context (x y : Cauchy.Real.Real).
  Example commute :
    RealComparison.compare (CauchyField.mul x y) =
      RealRing.mul (RealComparison.compare x) (RealComparison.compare y) :=
    CauchyField.compare_mul x y.
  About CauchyField.compare_inverse.
  Check CauchyField.strict.
End Products.
Check RealEmbedding.embedding.
Check CauchyField.hom.
Check CauchyField.transport_rational.
Check CauchyField.transport_add.
Check CauchyField.transport_mul.
Check CauchyField.transport_lt.
Check CauchyField.transport_le.
Print Assumptions CauchyField.compare_mul.
Print Assumptions CauchyField.transport_mul.
```

For rational operands the square also commutes with the two rational embeddings. The lower edge is a genuine ring map, `RealEmbedding.embedding`. To establish the upper edge, compare both sides in the Dedekind field, rewrite the comparison of rational points and apply injectivity. Inverse preservation takes explicit nonzero proofs. The image of an inverse has the required product with the image of its argument, so uniqueness of the inverse in the target field identifies it.

Finally compare `compare_mul` with `transport_mul`. The first is a pointwise statement with the explicit comparison map. The second identifies the whole binary operation after transporting it along the path of carriers. `OperationTransport.binary` uses path induction and the univalence computation law. Constants, unary operations, rational points and relations require their own families. This is stronger than simply identifying the two types, and is stated component by component.

[Field of cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md) · [Transport lemmas](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/Reindex.md) · [Locator search](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md)
