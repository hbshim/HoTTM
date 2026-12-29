# Ordinary mathematics with and without HoTT

29 December 2026 · [HoTTM at 7f81fadc96c9](https://github.com/hbshim/HoTTM/commit/7f81fadc96c9f9a2403afe34fb7d328f6438047a) · [Mathematical reference](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/00_outline.md)

Suppose every diagram in a family has a limit. Can I now use a function that assigns a limiting cone to each diagram? Suppose every fiber in a family has precisely two elements. Can I use a function that picks one element in each fiber?

In homotopy type theory (HoTT), the first answer is yes for a family of diagrams of fixed shape in a univalent category whose hom-types are sets. For the second, the two sheets of a double cover of the circle give a counterexample. What matters is **what a choice must respect**. The same principle that makes the limit available also prevents a choice of roots.

The conventional arguments here are informal. The linked declarations are results in HoTTM, a development in the Rocq proof assistant. The *client* at the end gives new examples checked against that revision. These cases were chosen for a visible difference in what the next proof can use. They give no estimate of how common such differences are.

An equality $p:X=Y$ lets us [transport](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Equality.v#L251-L260) an element of $P(X)$ to one of $P(Y)$ for any family $P$. [Univalence](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Equivalence.v#L39-L56) turns a specified equivalence $e:X\simeq Y$ of types in a common universe into such an equality, $\operatorname{ua}(e)$. For a structured object we must still account for its structure. On paper we usually do this by saying how to carry the structure along an isomorphism. A proof assistant without univalence can formalize the same method, for instance by specifying how each construction acts on isomorphisms. Ordinary substitution for equality alone would require a further identification.

I write $\lVert A\rVert$ for mere existence, which forgets the witness. A proposition is a type any two of whose elements are equal. A set is a type whose equalities are propositions. When a proof by reflexivity succeeds in Rocq, the two sides agree by the computation rules available to its kernel. In either foundation one can ask separately about excluded middle and choice. I will flag where HoTTM invokes [excluded middle for propositions](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Logic.v#L180-L193).

## Can I use the limit without choosing a representative?

Let $s$ and $t$ be terminal in a category $C$. Take the unique arrows $s\to t$ and $t\to s$. Each composite is the identity because the relevant endomorphism is unique. This is the whole argument of [`terminal_isomorphism`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Category.v#L296-L300). It also explains why a mathematician freely says *the* terminal object. Any two ways of comparing three terminal objects agree by uniqueness.

For a diagram $F:J\to C$, repeat the argument in the [category of cones](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L14-L61). The legs $c_j:x\to F(j)$ satisfy $F(u)\circ c_j=c_k$ whenever $u:j\to k$. A map from $(x,c)$ to $(y,d)$ is an arrow $f:x\to y$ with

$$
d_j\circ f=c_j\qquad(j\in J).
$$

Now the unique isomorphism respects the projections. When a proof needs to turn a factorization through one cone into a factorization through the other, just compose with $f$. This is what one wants from [`limit_isomorphism`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L60-L61). See Mac Lane, *Categories for the Working Mathematician*, III.3–5.

A different request is to supply the *whole cone* as an argument to a function. In ordinary set theory, uniqueness of a record permits unique specification. Uniqueness up to unique isomorphism still allows many records. Even the empty diagram in sets admits every singleton as a limit. One usually fixes a particular singleton, uses an explicit construction for a family of limits, or phrases the next theorem invariantly. If only the isomorphism class is needed, selecting a representative would be wasted effort.

HoTTM lets us say exactly when the whole record is unique. Assume [categorical univalence](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Category.v#L303-L324) for $C$. The canonical map from $x=y$ to isomorphisms $x\cong y$ must be an equivalence. This is a hypothesis on the category. The univalence axiom for types does not confer it on every category. [`terminal_objects_form_prop`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Logic.v#L25-L31) pulls the unique isomorphism back to an equality and then identifies the terminality witnesses. For each source object, the assertion that the hom-type is contractible is itself a proposition.

**Passing to cones takes work.** HoTTM's construction here assumes [hom-sets in the target category](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Set.v#L3-L30). To prove [`cone_category_univalent`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L65-L84), project a cone isomorphism to its vertex isomorphism. Obtain a path $p:x=y$ *and* the equation saying that its canonical arrow is $f$. Induct on $p$, reducing it to reflexivity. The arrow is now identified with the identity, so $d_j\circ f=c_j$ and the unit law give $c_j=d_j$. Extensionality identifies the natural transformations. Hom-set truncation takes care of the proofs of commutativity. Finally one checks that the resulting cone equality gives back the original isomorphism. A path between vertices alone would leave the legs undetermined.

Write $L(F)$ for the type of cones together with their limiting property. [`limits_form_prop`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L86-L87) now applies the terminal-object theorem. By [the elimination rule for mere existence](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/PropositionalTruncation.v#L69-L73), the identity on $L(F)$ extends to a map $\lVert L(F)\rVert\to L(F)$. The client `family_of_limits` checks the consequence for diagrams of a fixed shape

$$
\left(\prod_{i:I}\lVert L(F_i)\rVert\right)\longrightarrow
\prod_{i:I}L(F_i).
$$

This step uses no choice axiom. We still have to prove existence for every $i$. The output supplies cones and their universal properties. For instance, given a cone $a$ over $F_i$, apply [`limit_factorization`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L56-L58) to the recovered witness. Its result contains the unique map from $a$ to that limit cone and the leg equations. Further functoriality has to be established if it is wanted.

For sets one can see both sides of the distinction. The usual compatible tuples satisfy $F(h)(a_j)=a_k$ for each $h:j\to k$. The coordinate projections give a cone, and a competing cone sends each element to the tuple of its images. [`set_limit`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/Limits.v#L178-L188) proves existence this way. With [`set_category_univalent`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/CategoryTheory/FunctorCategories.v#L120-L133), the client `identify_tuple_limit` identifies *any* supplied limiting cone with this one, including the projections. One can substitute in a family depending on the entire limit. The tuple construction already solved the selection problem for these diagrams. The general rule also works when only mere existence is supplied. A category retaining distinct tags on isomorphic singleton objects would fail the univalence hypothesis.

**Checked types** · [Limits and kernels](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-category.md#24-limits-and-kernels)

## Moving a basis, including choices already made

Let $h:X\to Y$ be a homeomorphism. Suppose we have a countable basis $(B_n)$ and a point $b_n\in B_n$ for each inhabited member. Empty members are allowed. We want those data on $Y$, and then a countable dense subset.

Send $B_n$ to $h[B_n]$ and $b_n$ to $h(b_n)$. The inverse is continuous, so the images are open. Pull an open neighborhood of $h(x)$ back to $X$, refine it at $x$ by a basic open, and push that open forward. This proves the basis property. The selected points meet every nonempty open. If density alone were the goal, taking the image of the dense set would suffice.

The formula for the new basis is excellent for answering membership questions. The attraction of equality appears when the next argument just wants the data, with all of their dependencies intact. In HoTTM a [space](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Spaces.v#L23-L48) bundles a set with a topology. For carrier equivalence $e$ and topologies $T,S$, one must prove

$$
\operatorname{transport}_{\mathrm{Topology}}(\operatorname{ua}(e),T)=S.
$$

[`transport_topology`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/SpaceIdentity.v#L64-L72) uses induction on equivalences to reach the identity map. Continuity in the two directions now gives the two inclusions of open families. [`topology_ext`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Spaces.v#L50-L70) identifies their predicates and their structural proofs. The proof of sethood is also unique. [`homeomorphism_space_eq`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/SpaceIdentity.v#L88-L95) combines all this into $p:X=Y$.

In the client, `basis_with_choices` is a family $D$ over spaces. Its point selector takes an index and evidence of *mere* inhabitation of that basic open. The whole construction of `move_basis` is $\operatorname{transport}_D(p,b)$. Feeding its two witnesses to [`second_separable`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Covers.v#L140-L151) gives `separable_target`. That theorem uses the inhabited indices as a subset of $\mathbb N$. Its [closure argument](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Filters.v#L8-L17) carries a dependence on excluded middle. Moving the basis does not. The points were supplied on $X$. [`second_countable`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Covers.v#L90-L93) alone gives only mere existence of a basis, with no such selector.

**How do I recover the formula?** To prove in `moved_membership` that the transported basis $B'$ satisfies

$$
B'_n(h(x))=B_n(x)
$$

as propositions, I first had to show that projecting $p$ to carriers gives $\operatorname{ua}(e)$. Then [`transport_ua`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/UnivalentFamilies.v#L109-L111) identifies the transported point with $h(x)$. Equality induction handles membership. This work is unnecessary for `separable_target`. It is precisely the work the direct image formula made easy. Once the equality of spaces is available, every later family over spaces gets a transport map. Identifying that map with a particular formula is a separate theorem.

The choice of bundle matters. [`isometry_space_eq`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/MetricConvergence.v#L216-L220) takes an equivalence preserving all distances and concludes exactly `underlying_space X = underlying_space Y`. The [forgetful operation](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Topology/Metrics.v#L247-L255) keeps the induced topology. This equality lets us move topological data such as the basis. To compare the actual distances we still have the original isometry hypothesis. Equality of the metric bundles would require a further theorem.

**Checked types** · [Homeomorphisms](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-topology.md#72-maps-and-constructions) · [Isometries](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-metrics.md#82-continuity-and-rates)

## What is transported between the two real lines?

The question “Is addition monotone?” is a useful test because the proof needs both an operation and an order. Write $C$ for Cauchy values and $D$ for Dedekind values. In both presentations the weak order is inclusion of lower sets.

In this development a [Cauchy name](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/Cauchy.v#L16-L45) supplies rational endpoints $l_\epsilon,u_\epsilon$ at each positive rational tolerance, with $l_i\le u_j$ for all $i,j$ and $u_\epsilon<l_\epsilon+\epsilon$. Its value keeps the lower set

$$
L=\{q\in\mathbb Q\mid \exists\epsilon,\ q<l_\epsilon\}
$$

and mere evidence that a name realizes it. A [Dedekind value](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/Dedekind.v#L15-L55) keeps an inhabited, bounded, downward closed, rounded lower set with a locatedness proof. Both value types are sets. The [forward comparison](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/RealComparison.v#L32-L75) keeps $L$ unchanged. In particular `RealComparison.order` is proved by reflexivity.

The inverse is the substantive existence question in either treatment. For each cut $x$, [`RealComparison.equivalence`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/RealComparison.v#L124-L130) asks for $\lVert\prod_\epsilon \mathrm{Interval}(x,\epsilon)\rVert$. The truncation surrounds a *whole family* of brackets. Separate assertions of existence at each tolerance would leave a selection problem. A [locator](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/Locators.v#L15-L18) chooses, for $q<r$, one of $q<x$ and $x<r$. With one lower witness its answers let us search a rational grid at every tolerance. [`LocatorSearch.brackets`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/LocatorSearch.v#L86-L95) can therefore use mere existence of the starting witness inside the truncated conclusion. [`Locators.classical`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/Locators.v#L53-L61) supplies a locator using excluded middle. This yields the comparison $e:C\simeq D$ without a countable choice axiom. The search depends on the locator. Turning the resulting equivalence into equality comes later.

In conventional analysis we can now work in either presentation by the comparison over the rationals. If addition has already been built on $D$, define it on $C$ by

$$
x+_C y=e^{-1}(e(x)+_D e(y)).
$$

This is [`Reindex.add`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Algebra/Reindex.v#L12-L22), used in [`CauchyField.ring`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/CauchyField.v#L16-L30). Given $x\le z$ and $y\le w$, we want $x+_C y\le z+_C w$. Compare both sums in $D$, use preservation of addition twice, and apply monotonicity there. On cuts the same rational witnesses below $x$ and $y$ work below $z$ and $w$. The client `cauchy_sum_by_comparison` checks this argument with [`Differences.add_le`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/CutDifferences.v#L16-L21).

I checked the same statement a second way. Put $p=\operatorname{ua}(e)$, called [`CauchyField.identification`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/CauchyField.v#L48-L68). The two compatibility proofs are `CauchyField.transport_add` and `CauchyField.transport_le`,

$$
\operatorname{transport}_{T\mapsto T\to T\to T}(p,+_C)=+_D,
$$

$$
\operatorname{transport}_{T\mapsto T\to T\to\mathrm{HProp}}(p,{\le_C})={\le_D}.
$$

The [operation and relation lemmas](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Algebra/Reindex.v#L95-L128) account for the inputs as well as the output. The client `move_law` takes *any* family $P(T,+,\le)$ and turns $P(D,+_D,\le_D)$ into $P(C,+_C,\le_C)$. Induct on $p$ and then on the two field equalities. What remains is the identity. The instance `cauchy_sum_monotone` uses the same cut theorem as before.

For this one inequality the direct argument has little overhead. The reusable result is the quantified statement about $P$. One need supply no new proof that $P$ respects the comparison. Its scope is exact. A family involving a named embedding or an approximation algorithm needs corresponding data. Both proofs here inherit excluded middle, including its use for locatedness in [`CutAddition.cut`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/CutAddition.v#L61-L83). The release itself [checks transport of multiplication](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Tests/Integration/OrderedTower.v#L44-L47), while its [calculation of the square of the Cauchy value for the square root of two](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Tests/Integration/OrderedTower.v#L22-L43) uses the explicit comparison and injectivity.

### A correct answer that stops computing

Take the gap $(1,2)$ for $\sqrt 2$. [Both locator answers are defensible](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Tests/Integration/RealNumbers.v#L7-L33). The bisection procedure chooses the second branch, $\sqrt 2<2$, encoded by $1$. The [implementation](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Analysis/SquareRootTwo.v#L64-L80) first inspects the answer on the Cauchy name and transports the evidence inside the chosen branch across `SquareRootTwo.comparison`.

I tried transporting the *entire locator* across that same equality of cuts. Same name, same gap, same proof of equality. The branchwise answer reduces to $1$ by reflexivity. The answer obtained by transporting the whole locator fails that test. Equality induction in `answer_transport` nevertheless proves that the answers agree, so `whole_agrees` proves the second is $1$ too. A calculation which needs to branch immediately benefits from the first implementation. The obstruction here occurs even for an equality between two cuts. It would be a mistake to attribute every such obstruction to univalence.

**Checked types** · [The comparison of real lines](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#63-locators-and-the-inverse) · [Roots and approximation](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-analysis.md#64-roots-and-approximation)

## Which part of integer arithmetic did univalence buy?

Start with the [set quotient of pairs of naturals](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/FormalDifferences.v#L10-L34) by $(a,b)\sim(c,d)$ when $a+d=c+b$. To calculate, use [zero and signed positive magnitudes](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/Integers.v#L7-L26). Write $v$ for passage from a signed integer to its class and $n$ for normalization. Uniqueness of a signed representative makes [normalization on the quotient](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/FormalDifferences.v#L157-L185) possible. [`Comparison.equivalence`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/IntegerComparison.v#L43-L52) packages these maps and their inverse laws.

Given independently implemented arithmetic, a bijection is only the start. Prove $v(x+y)=v(x)\oplus v(y)$ and $v(xy)=v(x)\otimes v(y)$. For opposite signs the first proof must compare cancellation of successors with equality in the quotient. The second reconciles a tail-recursive product with a primitive recursive one. These are [`Comparison.value_add`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/IntegerComparison.v#L80-L92) and [`Comparison.value_mul`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/IntegerComparison.v#L122-L137).

Now prove distributivity on signed integers. Apply $v$, use those identities, [distribute in the quotient](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/FormalDifferences.v#L117-L122), and use injectivity. The [native Trocq registrations](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/IntegerComparison.v#L139-L180) let the tactic perform this bookkeeping. The [ring and domain](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/IntegerComparison.v#L181-L212) retain the signed operations. One use is [`Fractions.trans`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/Fractions.v#L80-L88). For fractions $a/b$, $c/d$, $e/f$, the equations $ad=bc$ and $cf=de$ give $d(af)=bcf=bde=d(be)$. Cancel the positive middle denominator $d$ to obtain $af=be$. The [cancellation law](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Arithmetic/FormalDifferences.v#L253-L260) was transferred too, including the premise that the factor is nonzero. The work saved in applying the preservation laws belongs to automation. The operations that compute were chosen by the implementer.

Here one can isolate the cost of **axiomatic univalence**. Let $e$ denote `Comparison.equivalence` in both columns. In the first, apply $e$ directly. In the second, let $t(x)$ be transport of $x$ in $T\mapsto T$ along $\operatorname{ua}(e)$. I checked the following pairs in the same client.

| Question for Rocq | Explicit map | Transport |
| --- | --- | --- |
| Does the image of a variable $x$ reduce to $v(x)$? | Yes | No |
| Does normalizing the image of $-3$ reduce to $-3$? | Yes | No |

Both transport equalities have proofs. `cast_agrees` uses `transport_ua`, and applying $n$ to that path settles the closed calculation. The issue is that the kernel cannot finish these two tests by conversion. Using the explicit map preserves the ordinary normalization algorithm. Even the signed product $(-3)\cdot4=-12$ reduces directly in the packaged ring. Passing through type equality here adds a proof obligation. This is specific to [how this revision supplies univalence](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Equivalence.v#L39-L56). The calculation establishes a difference in reduction, irrespective of running time.

**Checked types** · [Two copies of the integers](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-numbers.md#51-two-copies-of-the-integers)

## A choice that would have to come back to itself

Return to the second question. Consider the double covering $z\mapsto z^2$ of the ordinary unit circle. Can we choose one square root **continuously** at every point? Follow $e^{it}$ from $t=0$ to $2\pi$. A continuous choice divided by $e^{it/2}$ would be a continuous function from an interval to $\{1,-1\}$, hence constant. The chosen root would finish at the negative of its starting value. Equivalently, work directly with the monodromy action. A section would give a fixed point of the transposition. This last argument takes one line once the action is given.

The matched HoTTM problem starts at that same stage, with the two sheets and their permutation. The [higher inductive circle](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/BasicHigherInductiveTypes.v#L9-L18) has a base point $b$ and a generating loop $\ell:b=b$. By [`circle_maps_equiv`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/Spheres.v#L19-L27), giving a map out of it amounts to giving a point and a loop in the target. Use a universe as target. Give the two-element type $\mathbf 2$ and the path $\operatorname{ua}(\sigma)$ for the [swap](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Mathematics/UnivalentFamilies.v#L26-L31) $\sigma$. This defines a family $E$.

The client `around` proves

$$
\operatorname{transport}_E(\ell,a)=\sigma(a).
$$

It uses the [loop computation rule](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Tests/HIT/Computations.v#L42-L45) and the computation path for univalence. For any dependent function $s:\prod_z E(z)$, [dependent application](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/DependentEquality.v#L247-L252) gives

$$
\operatorname{transport}_E(\ell,s(b))=s(b).
$$

The two equations would make $s(b)$ a fixed point. Checking the two elements rules this out. The same calculation at $0$ shows that $\ell$ cannot equal reflexivity.

Why, then, can we say every fiber has two elements? The assertion $\lVert\mathbf 2\simeq E(z)\rVert$ is a proposition. Circle induction starts with the identity labeling at $b$. The required agreement around the loop follows from propositionality. Thus the client checks both

$$
\prod_{z:S^1}\lVert\mathbf 2\simeq E(z)\rVert
\qquad\text{and}\qquad
\neg\left(\prod_{z:S^1} E(z)\right).
$$

In particular a simultaneous labeling is impossible, since evaluating each label at $0$ would give a section.

The distinction is useful even to someone who already thinks in terms of group actions. A set-theoretic function on the underlying points could pick the root with argument in $[0,\pi)$. In the conventional covering problem the word *continuous*, or the requirement of equivariance in the action description, does essential work. In this presentation **every dependent function already respects the loop**. Even a proposed general-purpose selector must do so. There is no appeal to a failure of ordinary choice for families indexed by a set. The base has a nontrivial loop. Replacing it by a set would force that loop to be reflexivity and destroy this example. The price is visible in the computation. The explicit swap sends $0$ to $1$ by reflexivity. Transport around the loop has the same value only by a proof in this implementation. The client proves the obstruction for the specified monodromy. It does not construct a comparison of the synthetic circle with a bundled topological space or classify coverings.

**Checked types** · [Spaces from generators](https://github.com/hbshim/HoTTM/blob/main/docs/mathematical-reference/types-hott.md#13-spaces-from-generators)

## Which information should we keep?

For limits I would keep the unique isomorphism when I want the arrow. I would keep the proof that the whole type of limits is a proposition when I want to work from mere existence. The basis example shows why equality is particularly useful when later constructions can depend on several pieces of data at once. The circle puts a limit on that freedom. The same substitution rule that carries a construction also forces it to respect every symmetry represented by an equality.

For computations I would keep the maps, names and locators in hand. A proof of the answer can survive a change of representation even when direct evaluation stops. I would ask two questions before replacing a map by an equality. What must the next theorem be allowed to substitute into? What must the next calculation actually reduce to?

## Assumptions behind the comparisons
I used Rocq 9.1.1 with `-noinit`. Source links use the [checked tree](https://github.com/hbshim/HoTTM/tree/7f81fadc96c9f9a2403afe34fb7d328f6438047a). The arguments on the conventional side are mathematical comparisons. All source links and line ranges were checked against this Git revision.

Universe levels must allow the indicated families. The set-valued limit uses diagrams small enough for the compatible tuples in the chosen universe of sets. Topologies use the indicated truth universe for subsets. Real operations use the fixed comparison instance. The circle recursor takes values in a universe containing the two-element type, so the universe itself lives one level higher. No resizing or universe collapse was used.

`Print Assumptions` reports dependencies of these implementations. It does not prove that every argument must use them. In the following table U means `ua` and `ua_counit`, with any additional [univalence laws](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Equivalence.v#L43-L46) written separately. G means [`FreeEqualityGroupoid.mor`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/FreeEqualityGroupoid.v#L36-L38), used also in constructions of truncations. B is [`FreeEqualityGroupoid_compt1`](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/FreeEqualityGroupoid.v#L65-L69). L is `lem`. Function extensionality is [derived](https://github.com/hbshim/HoTTM/blob/7f81fadc96c9f9a2403afe34fb7d328f6438047a/Foundation/Equivalence.v#L707-L715).

| Checked terms | Global assumptions |
| --- | --- |
| `terminal_isomorphism`, `move_law`, `Reindex.ring`, `Integer.mul` | None |
| `terminal_objects_form_prop`, `limit_isomorphism`, `cone_category_univalent`, `limits_form_prop`, `set_limit` | U |
| `identify_tuple_limit` | U, `ua_unit`, `ua_right_coherence` |
| `family_of_limits`, `RealComparison.compare`, `LocatorSearch.brackets`, `whole_agrees`, `SignedRing.domain`, `Fractions.trans` | U, G |
| `homeomorphism_space_eq`, `moved_membership` | U, G, `ua_unit` |
| `second_separable`, `LocatorSearch.comparison`, `CauchyField.identification`, `CauchyField.transport_add`, `CauchyField.transport_le`, both sum proofs | U, G, L |
| `isometry_space_eq`, `separable_target` | U, G, `ua_unit`, L |
| `circle_maps_equiv`, `around`, `no_section`, `nontrivial_loop` | U, G, B |

In particular a proof may depend on univalence through extensionality or the quotient infrastructure without transferring an operation by `ua`. Conversely, adding a hypothesis of categorical univalence is a mathematical restriction even when no new global axiom is declared.

## Replay the examples

Use the [checked revision](https://github.com/hbshim/HoTTM/commit/7f81fadc96c9f9a2403afe34fb7d328f6438047a) in the HoTTM development environment with its libraries built. The following is one Rocq file. Each `Fail` asks Rocq to reject a proposed proof by reflexivity. An accompanying proof establishes the equality.

```coq
From HoTTM.Mathematics.CategoryTheory Require Import Limits.
From HoTTM.Mathematics.Topology Require Import SpaceIdentity MetricConvergence Covers.
From HoTTM.Mathematics.Analysis Require Import CauchyField SquareRootTwo BisectionValue.
From HoTTM.Mathematics.Arithmetic Require Import IntegerComparison Fractions.
From HoTTM.Mathematics Require Import Spheres UnivalentFamilies EquivalenceAlgebra.

(* Choose a limit only after proving uniqueness of the entire datum. *)
Definition recover_limit {J C : Category} (F : Functor J C)
    (s : has_hom_sets C) (u : categorically_univalent C) :
    PropTrunc (limits F s) → limits F s :=
  PropTrunc_rec (limits_form_prop F s u) (id _).

Definition family_of_limits {I : Type} {J C : Category} (F : I → Functor J C)
    (s : has_hom_sets C) (u : categorically_univalent C)
    (existence : ∏ i, PropTrunc (limits (F i) s)) : ∏ i, limits (F i) s :=
  λ i ↦ recover_limit (F i) s u (existence i).

Definition tuple_limit {J : Category} (F : Functor J set_category) :
    limits F set_category_has_hom_sets :=
  @TerminalObject.literal (cone_category F set_category_has_hom_sets)
    {| obj := projection_cone F; witness := set_limit F |}.

Definition identify_tuple_limit {J : Category} (F : Functor J set_category)
    (l : limits F set_category_has_hom_sets) : l = tuple_limit F :=
  limits_form_prop F set_category_has_hom_sets set_category_univalent l (tuple_limit F).

(* Move the basis, use it, then recover its formula at a point. *)
Definition basis_with_choices (X : TopologicalSpace) :=
  ∑ B : ℕ → Subset (TopologicalSpace.carrier X),
    is_basis (topology X) B × (∏ i : ∑ n, inhabited (B n), ∑ x, B i.1 x).

Definition move_basis {X Y : TopologicalSpace} (h : Homeomorphism (topology X) (topology Y))
    (b : basis_with_choices X) : basis_with_choices Y :=
  transport basis_with_choices (@homeomorphism_space_eq X Y h) b.

Definition separable_target {X Y : TopologicalSpace}
    (h : Homeomorphism (topology X) (topology Y)) (b : basis_with_choices X) :
    separable (topology Y) :=
  let d := @move_basis X Y h b in second_separable d.2.1 d.2.2.

Definition projection_fixed {X} (s t : is_set X) (T S : Topology X)
    (e : s = t) (q : T = S) :
    ap TopologicalSpace.carrier (ap (λ a ↦ space_at a T) e · ap (space_at t) q)%_eq = refl X.
Proof.
  revert S q. elim e using eq_dom_rect. intros S q.
  elim q using eq_dom_rect. exact (refl _).
Defined.

Definition projection_space_eq {X Y} (s : is_set X) (t : is_set Y) (T : Topology X)
    (S : Topology Y) (p : X = Y) (q : transport Topology p T = S) :
    ap TopologicalSpace.carrier (space_eq s t T S p q) = p.
Proof.
  revert t S q. elim p using eq_dom_rect. intros t S q.
  exact (projection_fixed s t T S
    (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop
      (λ y ↦ HProp.witness (propositionality_prop (x = y)))) s t) q).
Defined.

Definition projection_homeo {X Y : TopologicalSpace} (h : Homeomorphism (topology X) (topology Y)) :
    ap TopologicalSpace.carrier (@homeomorphism_space_eq X Y h) = ua (homeo_equiv h).
Proof.
  revert h. elim X using TopologicalSpace.TopologicalSpace_rect. intros A s T.
  elim Y using TopologicalSpace.TopologicalSpace_rect. intros B t S h.
  exact (projection_space_eq s t T S (ua (homeo_equiv h))
    (transport_topology T S (homeo_equiv h) (homeo_continuous h) (homeo_inverse_continuous h))).
Defined.

Definition move_point {X Y : TopologicalSpace} (h : Homeomorphism (topology X) (topology Y))
    (x : TopologicalSpace.carrier X) :
    transport TopologicalSpace.carrier (@homeomorphism_space_eq X Y h) x = homeo_equiv h x :=
  (transport_compose (λ T : Type ↦ T) TopologicalSpace.carrier (@homeomorphism_space_eq X Y h) x ·
    ap (λ p ↦ transport (λ T : Type ↦ T) p x) (@projection_homeo X Y h) ·
    transport_ua (homeo_equiv h) x)%_eq.

Definition basis_membership {X Y : TopologicalSpace} (p : X = Y) (b : basis_with_choices X)
    (n : ℕ) (x : TopologicalSpace.carrier X) :
    (transport basis_with_choices p b).1 n (transport TopologicalSpace.carrier p x) = b.1 n x.
Proof. elim p using eq_dom_rect. exact (refl _). Defined.

Definition moved_membership {X Y : TopologicalSpace} (h : Homeomorphism (topology X) (topology Y))
    (b : basis_with_choices X) (n : ℕ) (x : TopologicalSpace.carrier X) :
    (@move_basis X Y h b).1 n (homeo_equiv h x) = b.1 n x :=
  (ap ((@move_basis X Y h b).1 n) (@move_point X Y h x)⁻¹%_eq ·
    basis_membership (@homeomorphism_space_eq X Y h) b n x)%_eq.

(* Prove one law by identification and by the explicit comparison. *)
Definition monotone_sum (T : Type) (op : T → T → T) (r : T → T → HProp) :=
  ∏ x y z w : T, r x z → r y w → r (op x y) (op z w).

Definition move_law (P : ∏ T : Type, (T → T → T) → (T → T → HProp) → Type)
    {X Y : Type} (p : X = Y) (f : X → X → X) (g : Y → Y → Y)
    (r : X → X → HProp) (s : Y → Y → HProp)
    (a : transport (λ T : Type ↦ T → T → T) p f = g)
    (b : transport (λ T : Type ↦ T → T → HProp) p r = s) :
    P Y g s → P X f r.
Proof.
  revert g s a b. elim p using eq_dom_rect. intros g s a b.
  change (f = g) in a. change (r = s) in b.
  elim a using eq_dom_rect. elim b using eq_dom_rect. exact (id _).
Defined.

Definition cauchy_sum_monotone : monotone_sum Cauchy.Real.Real CauchyField.add Cauchy.le :=
  move_law monotone_sum CauchyField.identification CauchyField.add CutAddition.add
    Cauchy.le Dedekind.le CauchyField.transport_add CauchyField.transport_le
    (λ x y z w ↦ @Differences.add_le x y z w).

Definition cauchy_sum_by_comparison : monotone_sum Cauchy.Real.Real CauchyField.add Cauchy.le.
Proof.
  intros x y z w h k.
  change (HProp.carrier (Dedekind.le (RealComparison.compare (CauchyField.add x y))
                                     (RealComparison.compare (CauchyField.add z w)))).
  rewrite (CauchyField.compare_add x y). rewrite (CauchyField.compare_add z w).
  exact (@Differences.add_le (RealComparison.compare x) (RealComparison.compare y)
    (RealComparison.compare z) (RealComparison.compare w) h k).
Defined.

(* Compare two ways of carrying the answer to the same query. *)
Local Open Scope rational_scope.
Definition gap : (1 // 1) < (2 // 1) :=
  RationalOrder.intro (Fractions.integral 1%Z) One.pt.
Definition whole_locator : Locator SquareRootTwo.dedekind :=
  transport Locator SquareRootTwo.comparison (RealComparison.locator SquareRootTwo.approximation).
Example branchwise : Locators.answer (SquareRootTwo.locator _ _ gap) = 1%nat := refl _.
Fail Example wholesale : Locators.answer (whole_locator _ _ gap) = 1%nat := refl _.

Definition answer_transport {x y : Dedekind.Real.Real} (e : x = y) (l : Locator x) :
  Locators.answer (transport Locator e l _ _ gap) = Locators.answer (l _ _ gap).
Proof. elim e using eq_dom_rect. exact (refl _). Defined.

Definition whole_agrees : Locators.answer (whole_locator _ _ gap) = 1%nat :=
  answer_transport SquareRootTwo.comparison (RealComparison.locator SquareRootTwo.approximation).

(* Compare the explicit map and the map obtained by transport. *)
Example explicit_integer (x : ℤ) : Comparison.equivalence x = Comparison.value x := refl _.
Fail Example cast_integer (x : ℤ) :
  transport (λ T : Type ↦ T) (ua Comparison.equivalence) x = Comparison.value x := refl _.
Definition cast_agrees (x : ℤ) :
  transport (λ T : Type ↦ T) (ua Comparison.equivalence) x = Comparison.value x :=
  transport_ua Comparison.equivalence x.

Example signed_computes :
    CommutativeRing.mul SignedRing.ring (-3)%Z 4%Z = (-12)%Z := refl _.
Definition explicit_roundtrip (x : ℤ) :
    Equiv.inverse Comparison.equivalence (Comparison.equivalence x) =
    Comparison.normalize (Comparison.value x) := refl _.
Example integer_normal_form_at_minus_three :
    Comparison.normalize (Comparison.equivalence (-3)%Z) = (-3)%Z := refl _.
Fail Example normalization_after_cast :
    Comparison.normalize (transport (λ T : Type ↦ T) (ua Comparison.equivalence) (-3)%Z) = (-3)%Z := refl _.
Definition normalization_after_cast_proved :
    Comparison.normalize (transport (λ T : Type ↦ T) (ua Comparison.equivalence) (-3)%Z) = (-3)%Z :=
  ap Comparison.normalize (cast_agrees (-3)%Z).

(* A family with two sheets and no section. *)
Definition flip := equiv_involution (A := Two) two_swap two_swap_involution.
Definition sheets : Circle → Type := Circle_rec Type Two (ua flip).
Example flip_zero : flip Two.zero = Two.one := refl _.
Definition around (b : Two) : transport sheets Circle.loop b = two_swap b :=
  (transport_compose (λ T : Type ↦ T) sheets Circle.loop b ·
   ap (λ p : Two = Two ↦ transport (λ T : Type ↦ T) p b)
     (Circle_rec_beta_loop Type Two (ua flip)) · transport_ua flip b)%_eq.

Definition no_fixed (b : Two) : two_swap b = b → Zero.
Proof.
  destruct b.
  - exact two_one_ne_zero.
  - intro p. exact (two_one_ne_zero p⁻¹%_eq).
Defined.

Definition no_section (s : ∏ z, sheets z) : Zero :=
  no_fixed (s Circle.base) ((around (s Circle.base))⁻¹ · apd s Circle.loop)%_eq.

Definition merely_inhabited : ∏ z, PropTrunc (sheets z).
Proof.
  refine '(Circle_rect (λ z ↦ PropTrunc (sheets z)) (ptr Two.zero) _).
  apply prop_trunc_is_prop.
Defined.

Definition all_fibers_merely_two : ∏ z, PropTrunc (Two ≃ sheets z).
Proof.
  refine '(Circle_rect (λ z ↦ PropTrunc (Two ≃ sheets z)) (ptr (id_equiv Two)) _).
  apply prop_trunc_is_prop.
Defined.

Definition no_labeling (l : ∏ z, Two ≃ sheets z) : Zero :=
  no_section (λ z ↦ l z Two.zero).

Definition nontrivial_loop (e : Circle.loop = refl Circle.base) : Zero :=
  no_fixed Two.zero ((around Two.zero)⁻¹ ·
    ap (λ p : Circle.base = Circle.base ↦ transport sheets p Two.zero) e)%_eq.

Definition at_zero : transport sheets Circle.loop Two.zero = Two.one := around Two.zero.
Fail Definition at_zero_by_conversion : transport sheets Circle.loop Two.zero = Two.one := refl _.
```
