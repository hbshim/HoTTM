# Universe inference in HoTTM

The cumulative foundation through `Foundation/Equality.v` has a reviewed universe interface. The universe generality of a construction should be determined by its mathematical specification. Begin with ordinary polymorphic declarations and applications. Let Rocq infer levels where this gives a readable presentation and the intended domain. Use explicit instances, including in proofs, to express independent choices or to share repeated constructions. A historical argument position may describe only a proof used to build the object, even when the position occurs in the type. HoTTM exports `Set Universe Polymorphism` and `Unset Universe Minimization ToSet`. [Project settings](../Foundation/BasicTypes.v) · [Equality](../Foundation/Equality.v)

## Automatic minimization

Rocq infers the term and its universe graph first. In an ordinary HoTTM
source file the [sentence parser](../Infra/plugin/hottm_language.ml)
routes the original, located AST of a plain, explicitly typed
`Definition` to a [typed command](../Infra/plugin/term_definition.ml).
This happens without another command at the definition site.

```coq
From HoTTM.Foundation Require Import Equivalence.
Definition divert@{a u |} (A : Type@{a}) (x : A) (p : x = x) : x = x :=
  One.One_rect@{u a} (λ _ ↦ x = x) p One.pt@{u}.
Definition chosen (A : Type) (x : A) : x = x := divert A x (refl x).
Check @chosen@{0}.
Local Unset HoTTM Minimize Universes.
Definition control (A : Type) (x : A) : x = x := divert A x (refl x).
Check @control@{0 0}.
```

The identity family at the singleton point computes to the input path
even with variable `A`, `x` and `p`. Its auxiliary singleton height
can be 0. With 32 nested uses this removes 32 of 33 parameters. A fresh
caller composing two such paths needs one position instead of 65.
A transport whose motive lives strictly above the carrier retains both
levels. The [clients](../Tests/Universes/AutomaticUse.v.in) also check an
invariant token and a bit flip where the motive retains a height on a
variable scrutinee. Both bit constructors compute, but reflexivity at a
variable fails. Case analysis gives a pointwise path. Function
extensionality, derived from univalence, gives a path along which we
can transport a family. This does not add a judgmental reduction rule.

### Scope and decisions

* The automatic route covers closed polymorphic transparent terms with
  ordinary binders and a supplied result type. The interpreter uses
  `ComDefinition.interp_definition` once. It passes the original implicit
  arguments, type, declaration scope and evar map to
  `Declare.declare_definition` once. A rejected trial only discards local
  values. Source errors still go through Rocq. Use
  `Local Set HoTTM Universe Diagnostics.` to see the original width,
  constraints count, protected positions, proposed substitutions,
  actual trial count and validation or retention reason on this route.
* Sections, the foundation and infrastructure libraries, explicit universe
  binders and applications, attributes, program obligations, inferred
  result types, evaluation clauses, recursion, matches, private effects
  and unresolved holes are outside this automatic fragment. Some of
  these bypass the command entirely. Generators that call `Declare`
  directly do not pass through the public parser. Interactive endings
  have a proof state and completion hooks, not an unevaluated
  `DefineBody`. Rocq 9.1.1's ordinary declaration hook runs after
  registration. Handling either path requires owning the generator or
  an explicit step inside the proof.
* The [validator](../Infra/plugin/universe_minimization.ml) protects all
  levels in the type, named levels and globals. An unmentioned position
  cannot be a substitution source. Automatic trials also protect sorts,
  inductive instances, nontransparent references and type positions of
  transparent references. Only constraint-free contexts with at most
  64 levels and no sort qualities enter routine search. Admission visits
  at most 4,096 syntax nodes across the type and body, including each
  referenced constant's type and transparent body once. The traversal
  stops at the limit. This protects routine use from large dependency
  closures. A smaller term may still have expensive conversion.
* Level labels `v0`, `v1`, … follow first occurrence in the type then
  body, in kernel traversal and instance-slot order. Ambiguous maxima
  are unsupported. Each removable position tries 0, then the protected
  positions in occurrence order, with later retained positions prepended.
  Each attempt costs one trial, including a failed bound check. The
  default is 128 per declaration. `Local Set HoTTM Universe Trials 1.`
  changes the limit and `Local Unset HoTTM Universe Trials.` restores it.
  Exhaustion discards the whole proposal. Local opt-out and re-enabling
  use `Local Unset` and `Local Set HoTTM Minimize Universes.`
* Check the restricted context that registration will use. Require
  identical type, original relative order of retained positions, fewer
  parameters, and typing of both bodies. Every original instance must
  satisfy the smaller context and every smaller instance must extend via
  the substitution to satisfy all original constraints. Automatic use
  additionally requires the same bounds and kernel conversion of the
  open bodies over the **entire** original context. The ordinary fallback
  retains the original term on no benefit, unsupported input or a rejected
  check. Kernel checks run to completion. An interrupt or external timeout
  aborts the run. It never chooses an alternative vector.
* An inferred auxiliary position can disappear from a public vector.
  Explicit universe declarations pin such an interface. Opt out locally
  before a definition if a positional client needs its inferred vector.
  Check actual clients in both modes. `HOTTM_UNIVERSES=off` builds the
  language with the default disabled. The default is `on`. This input is
  tracked by Dune and by the build and editor identity. Keep comparison
  builds in separate caches.

### Reviewed proof specialization

For a solved transparent proof with one initial goal and no private
effects, place `Specialize Proof Universes 2000000.` immediately before
`Defined.` only after specifying its laws and checking all clients.
The number is an explicit work budget. This [proof step](../Infra/plugin/reviewed_universes.mlg)
uses the same deterministic order, domain and typing checks, allows
constrained contexts and specializes auxiliary positions beyond the
automatic fragment. It checks the replacement by exact refinement and
compares the resulting statement, body, ordered instance and bounds.
The usual proof ending retains responsibility for declaration checks,
discharge and hooks. An inadmissible proposal or exhausted budget fails
the step. No new declaration has been registered. The explicit step
does not demand conversion to the entire prior proof. It cannot establish
a particular computation contract on its own. The following laws and
their fresh clients are part of the review.

## When an explicit level carries information

| Boundary | Reason |
| --- | --- |
| Sort-polymorphic elimination | The square and cube eliminators distinguish `Type`, `Prop`, `SProp` and the small recursor. An ordinary `Type` binder cannot express this choice. The motive may live strictly above or below the carrier. [Squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v) |
| Displayed paths and higher cells | The universe containing the transport need only bound the base and fiber. The action on the base path must compute at the base instance for the open whiskering comparison. The dependent square and cube have independently sized bases and fibers. [Projection lifts](../Foundation/EqualityAlgebra.v) · [Displayed composition](../Foundation/EqualityAlgebra.v) · [Strictly ordered clients](../Tests/Integration/PrimitiveElimination.v) |
| Quivers and their realizations | The equivalence between indexed and total quiver presentations uses the same chosen object and arrow levels on both sides. A primitive realization has to contain its generating arrows, even though its point constructor stores only vertices. Its dependent path computation must also accommodate the motive. Quiver descent distinguishes the vertex family from the universe of the realization. [Presentations](../Foundation/Equivalence.v) · [Primitive realization](../Foundation/FreeEqualityGroupoid.v) · [Descent](../Mathematics/QuiverRealizations.v) |
| Small representatives and univalence | `Small X` asks for a representative in a specified universe. Local smallness iterates that condition independently of the universe of its depth. Transporting a family indexed by a universe of types requires a common universe for its indices. [Small types](../Mathematics/SmallTypes.v) · [Univalent families](../Mathematics/UnivalentFamilies.v) |
| Classical principles | The excluded-middle axiom quantifies over every instance of its specification, including independently sized negations. Inferring the axiom from an unconstrained use of `LEM` can identify these levels. [Logic](../Foundation/Logic.v) · [Closed clients](../Tests/Integration/MathematicalStructures.v) |
| Generated and external interfaces | The HIT generator chooses the level that contains the stored label telescopes. Predicate and Trocq companion generation read the source declaration's discharged context. The native relational backend also specifies bounds for independent data and witnesses, including transfer into smaller targets. [HIT generator](../Infra/TrocqHITTranslation.v) · [Predicate generation](../Infra/plugin/derive_inductive_predicates.ml) · [Trocq clients](../Tests/Trocq) |
| Finite enumerations and concrete rings | Counts and their finite index type share the carrier's chosen universe. The two free auxiliary levels in propositional truncation are fixed there for the uniformly small finiteness and cardinal descriptions. The cyclic subgroup is taken at the ambient group's size. Both integer and residue rings have carrier in `Type@{0}`. One strict upper bound suffices to instantiate the integer operations and laws. The residue ring shares one instantiation of its transparent laws across uses. [Finite cardinality](../Mathematics/FiniteTypes.v) · [Integer arithmetic](../Mathematics/Arithmetic/FormalDifferences.v) |

A transparent proof can be sensitive to universe choices on *open* paths even when both versions compute on reflexivity. Check the intended type and the open computation. Use `Set Printing Universes` and `About` after section discharge. A closed client with `i < j` rejects an accidental identification that a use at `0` would accept. [Kernel and computation tests](../Tests/Integration)

## Choosing what to share

Write down the independent inputs, output size, elimination principle, assumptions and required computations before changing a declaration. Check variables as well as constructors. Use one client for each meaningful strict ordering and a small boundary client. Compare with an old body by conversion when a client depends on that computation. A timeout leaves that comparison open. Record the limit, then test the intended laws separately. Keep transparent computations transparent.

* A local cover quantifies over subsets. Its witness universe accommodates the powerset, membership in the family and inclusion. Membership in the set being covered can have a different size. The resulting neighborhood need not fit back into the truth universe of those subsets. See [opens](../Mathematics/Topology/Spaces.v) and [the small-interior test](../Tests/Integration/GeneralTopology.v).
* Formal differences are a fixed small quotient. The explicit instances of the quotient operations and ring laws in [formal differences](../Mathematics/Arithmetic/FormalDifferences.v) align their computations. The modulus and the witnesses of [divisibility](../Mathematics/Arithmetic/Residues.v) can still have either strict order. The two [numerical factorizations](../Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v) being compared require separate embeddings because their evidence can live at different levels.
* In [integer order](../Mathematics/Arithmetic/OrderedIntegers.v), induction toward zero makes the motive of the nonzero proof independent of the equality universe. This lets both arguments of [rational addition and multiplication](../Mathematics/Arithmetic/Rationals.v) share transitivity without bounding the sizes of the sign cases by the cancellation proof. See the [representative computations](../Tests/Integration/NumberSystems.v).
* [Propositional truncation](../Foundation/Truncation.v) keeps the input level, a bound for the carrier, the level of the resulting proposition and the higher level used in its construction. These choices need not coincide. Test [the strict lower bound above 0](../Tests/Integration/HigherInductives.v) before changing an inherited argument of [the quotient eliminator](../Foundation/Quotient.v).

When a vector changes, migrate explicit instances in proofs, tests, examples and generators together. Check the generated predicates, projections and eliminators on a fresh build. Retain an ordered instance where a generator actually consumes it. Prefer named mathematical operations to long vectors at use sites. The [audit](universe-audit.md) measures the discharged declarations.

## Indices and fibres

A category's object type and each of its hom-types have independent sizes. A total arrow stores the two objects and a hom, so its type must accommodate all three. HoTTM retains Rocq's default behavior for inductive indices. For example, the following empty family admits a small fiber over a large index type.

```coq
Inductive NoArrow@{o h |} (A : Type@{o}) : A → A → Type@{h} := .
```

With `-indices-matter`, the same declaration requires `o <= h`. The library does not enable that flag. [Quivers](../Foundation/Quiver.v) · [Inductive types in Rocq 9.1.1](https://rocq-prover.org/doc/V9.1.1/refman/language/core/inductive.html)

## Representative contexts

| Declaration | Before | Inferred interface |
| --- | --- | --- |
| `function_relation` | Two independent levels and no inequalities | The same two levels. The witness remains native equality in the codomain. |
| `Relation A B` and `RelatedPair R` | The presentation uses a common carrier level | The two endpoint types and the relation witnesses can each have their own level. The total pair fits in their maximum. |
| `Category` and `funext_equiv` | Two independent category levels, four extensionality levels and three bounds | These contexts survive inference. |
| `TypeSequence.cocone` and `TypeSequence.rect` | One and three levels respectively | Three and six levels. The natural-number index and the stage fibers can be chosen independently and still fit in a common colimit. |
| `DependentEqualityCube` | Independent base and fiber, both below a lift universe | The same two inequalities. Both strict orderings are exercised by closed clients. |

Auxiliary proof parameters can grow. Use a typed application such as `SetQuotient R` whenever the mathematics specifies only representatives, witnesses and the result. The executable manual shows both inferred applications and closed checks. Earlier context counts and timings refer to the versions measured there. [Manual](HoTTM-manual.md#universes) · [Earlier measurements](https://github.com/hbshim/HoTTM/blob/2ddf95b3043573c4a9eac74cba7cfff580b02470/docs/universe-minimization.md)

## Arithmetic normalization

Rocq infers `Nat.add@{i j} : Nat@{i} → Nat@{j} → Nat@{j}` without an inequality between the two levels. The natural-number type has irrelevant universe variance. Open additions can be judgmentally equal across different instances. The following example runs the old occurrence primitive directly and then uses the public rewrite tactic.

```coq
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.

(* The abstraction used by the old tactic, restricted to the first match. *)
Ltac2 Notation "pattern_source" p(constr) :=
  let (src, _) := SyntheticRewrite.endpoints p in
  let _ := Std.eval_pattern [(src, Std.OnlyOccurrences [1])] (Control.goal ()) in ().

Section MixedLevels.
  Universes i j t. Constraint 0 < i, i < j, j < t.
  Context (a b c : Nat@{t}).
  Local Open Scope nat_scope.
  Local Infix "⊕" := (Nat.add@{t t}) (at level 50, left associativity) : nat_scope.
  Local Infix "⊞" := (Nat.add@{i j}) (at level 50, left associativity) : nat_scope.

  Goal (a ⊕ b) ⊞ c = a ⊞ (b ⊕ c).
    Fail pattern_source (add_assoc a b c).
    exact (add_assoc a b c).
  Defined.

  Goal (a ⊕ b) ⊞ c = a ⊞ (b ⊕ c).
    rewrite (add_assoc a b c).
    exact (refl _).
  Defined.
End MixedLevels.
```

The direct proof and the rewrite consume the same associativity law. For the nested additions, structural matching demands that one lemma level equal both the inner level `t` and the outer level `i`. The original kernel universe graph already admits conversion of the two endpoints. The general matcher uses that conversion while preserving occurrence numbering and dependent motives. Arithmetic uses the ordinary rewrite notation for its ring laws. [Occurrence matcher and constraints](trocq-architecture.md) · [Normalizer and strictly ordered tests](../Mathematics/Arithmetic/NaturalArithmetic.v) · [General rewrite regressions](../Tests/Integration/SyntheticRewrite.v)

## Arithmetic contracts

These five transparent proofs have reviewed computational requirements. The
ordinary automatic policy additionally requires conversion with the entire old
body at arbitrary original levels. The reviewed proofs may choose different
instances of the same operations. Keep the complete type, its independent
positions and every legal instantiation, including named and constrained
parameters. Preserve the transitive assumptions. No additional mathematical
helper or transfer principle is needed.

| Declaration | Required behavior on open inputs |
| --- | --- |
| `FormalDifferences.abs_mul` | Multiplicativity for arbitrary integers. Preserve the sign eliminator, both branches and the natural multiple calculation. The value of the path at arbitrary integers need not be reflexivity. |
| `IntegerFactorization.abs_product` | Reduction on the empty list is `abs_nat 1`. On a cons the first path is `abs_mul` at the head and tail product, followed by congruence of left multiplication on the recursive result. |
| `IntegerFactorization.normalize_factorization` | The first projection maps absolute value over the input factors. Prime evidence comes from `all_map`. The evaluation path uses multiplicativity, the unit law and the list calculation, in that order. |
| `fundamental_theorem_of_arithmetic` | Both projections compute as `numerical_factorization_from_ufd` applied to the integer UFD. Existence remains truncated and uniqueness accepts independently supplied factorizations. |
| `fermat_little_theorem` | For any prime and arbitrary integer, including zero, reduce to the first projection of residue effectiveness applied to the power and finite-field calculation. No coprimality premise. |

Check each changed declaration and its actual consumers together. A shorter
vector requires a positional caller inventory. A cheaper last proof alone
does not establish a saving after including the upstream laws and importers.

### Checked arithmetic series

The [fresh calculations](../Tests/Universes/Arithmetic.v.in) state the
expected sign and product computations explicitly. For normalization,
factorization and Fermat, elaborate the right-hand calculations at their
own declared types with the reviewed policy, then compare projections by
reflexivity. This checks the intended calculation without requiring
conversion at every incidental instance of the former proof.

| Proof | Prior positions | Reviewed positions | Positions in type | Bounds (strict) | Body instance entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| `abs_mul` | 52 | 18 | 8 | 16 (12) | 581 |
| `abs_product` | 50 | 5 | 4 | 4 (4) | 121 |
| `normalize_factorization` | 404 | 59 | 15 | 69 (48) | 589 |
| `fundamental_theorem_of_arithmetic` | 6,199 | 525 | 44 | 545 (451) | 5,313 |
| `fermat_little_theorem` | 7,668 | 1,373 | 5 | 1,425 (1,104) | 7,457 |

These counts compare the proof series with its starting point at
`fa1826ef`. All five retain their type-position counts. The coordinated
series changes the instances available to later proofs. For example,
`numerical_factorization_from_ufd` goes from 1,631 to 892 and
`positive_integer_factorization` from 6,209 to 248. The largest declaration
in the four source modules remains `fermat_cube_obstruction` at 11,126
positions. Taken together, the 145 declarations have 85,246 positions
(previously 106,961) and 31 exceed 100 (previously 34). The same four
modules had identical cost rows with the reviewed steps alone. The
automatic singleton reduction is a separate effect.

The same fresh callers with the original proofs and the default off
give the first column of each pair below. The second uses the coordinated
proofs and the default on.

| Importer | Positions before → after | Body instance entries before → after |
| --- | ---: | ---: |
| One factorization proof | 6,200 → 239 | 6,204 → 530 |
| Both projections from separate applications | 6,200 → 239 | 12,640 → 1,292 |
| Fermat at one input | 7,667 → 616 | 7,673 → 1,378 |
| Fermat at two inputs | 15,330 → 1,227 | 15,360 → 2,770 |

Instance entries count occurrences, so a repeated proof need not double
the number of generalized positions. These are fixture costs. For
whole-build measurements and repeatable controls see
[the audit](universe-audit.md#Checking%20minimization).
