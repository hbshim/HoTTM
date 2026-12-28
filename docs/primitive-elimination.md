# Primitive case analysis and named elimination

In ordinary proofs, start with the named mathematical rule or HoTTM tactic that expresses the argument. A `destruct` proof is appropriate when its constructor cases make the argument substantially simpler and the dependencies remain clear. When implementing an eliminator, its universe context and its judgmental computation on a variable input are part of the interface. The examples use HoTTM's Rocq 9.1.1, universe polymorphism, cumulative inductives and `-noinit`. [Equality elimination](equality-elimination.md) · [Checked examples](../Tests/Integration/PrimitiveElimination.v)

## Implementing a foundational interface

For a nonrecursive inductive, try a primitive `destruct` when the motive quantifies over families or other data in independent universes. Make the dependencies explicit with `revert` before eliminating the index. HoTTM's equality has **two indices**. In a source-based elimination, abstracting the path can change the source as well as the target, so the family based at the source and its method must move together.

```coq
Definition based@{i m |} {A : Type@{i}} (a : A)
  (P : ∏ b, eq@{i} a b → Type@{m}) (d : P a (refl a))
  (b : A) (p : a = b) : P b p.
Proof.
  revert P d. destruct p as [x]. intros P d. exact d.
Defined.
```

The generalized motive has sort `Type@{max(i,m+1)}`. A kernel case accepts that expression. Applying `eq_rect@{i h}` to the same motive requires `i ≤ h` and `m < h`. Both proofs compute to `d` at reflexivity. At a common admissible instance, their **whole functions** are convertible. The domain and codomain interfaces therefore expose `@{i m |}`. The abstract construction `typefamily_on_eqs_unbased_to_based` still calls its supplied `J` at reflexivity. The application to a variable `J` is computationally observable. [Equality implementation](../Foundation/Equality.v) · [Abstract-rule regression](../Tests/Integration/FoundationalInterfaces.v)

Equality squares and cubes have derived eliminators `EqualitySquare_rect` and `EqualityCube_rect`. They compute on the reflexive diagram and allow an independent motive universe. The dependent square compares two composite lifts over its base square. The dependent cube compares the two routes of lifted faces over its base cube. Both types live in the fibre universe `j` and expose `@{i j k | i <= k, j <= k}`. The level `k` accommodates the total space of a family with base in `i` and fibres in `j`. [Squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v) · [Closed universe clients](../Tests/Integration/IdentityAndTruncation.v)

A named rule works well when its motive already fits an available level. For example, `Eq.inv` applies `eq_rect@{i i}` and has the closed signature `@{i |}`. Its primitive alternative checks against the original whole function by `refl`. A product or Sigma can similarly be inspected with either a primitive case or `Sig.Sig_rect`. On a coproduct, `Sum.Sum_rect` presents the two branch maps directly. A named nonrecursive rule typically unfolds to a case. The stored application and the stored case can have different sizes even then. [Equality interface](../Foundation/Equality.v) · [Open inversion, product and sum examples](../Tests/Integration/PrimitiveElimination.v)

## Using a mathematical interface

| Argument | Choice in HoTTM |
| --- | --- |
| Ordinary two-endpoint path induction | Use `elim p` or `elim p using eq_rect`. Revert the hypotheses that should vary with the endpoints. |
| A path starts or ends at a specified point | Use `eq_dom_rect` or `eq_cod_rect`. The earlier spelling `eq_cod_based_rect` has the same computation. |
| A pair, coproduct, or ordinary inductive structure supplies its fields | Use projections to read fields, a named rule to present a family of methods, or `destruct` when the constructor pattern expresses the proof more directly and the resulting motive passes the open conversion check. |
| Nested indexed cases | Choose the order in which the proof should compute. Preserve that order and the generalized telescope. The two projections of `pair_eq` first inspect the first path, then the second. |
| Inspect one constructor of a recursive type | Use `destruct` for a one-layer observation. A predecessor defined with `Nat_rect` still contains a fixpoint when its step ignores the induction hypothesis. It agrees with the case-defined predecessor at each constructor, and the two functions are stuck differently on a variable natural. |
| A step needs a result for smaller data | Use induction or the named recursor. The successor step of `copy_nat_identity` applies `ap Nat.succ` to the induction hypothesis. The recursive steps of `truncated_forall` and the occurrence matching proof need hypotheses of their own. |
| Equivalence, truncation, quiver realization or another HIT supplies the mathematical rule | Use its eliminator. On `FreeEqualityGroupoid` the point method and edge coherence both belong to the eliminator. Path computation uses the supplied beta law. The integration suite checks rejection of primitive client elimination and distinguishes different edge methods on a variable input. |
| Both spellings produce a large term or a large universe context | Inspect what the motive quantifies over, which facts the statement already requires, and which polymorphic lemmas recur in the elaborated term. A named intermediate proof or an explicit universe instance can share work. Check former open clients before changing the construction. |

The product proofs, recursive examples, and HIT computations have executable clients. The equality tactic's preview displays which endpoints each available rule can vary. [Product proofs](../Mathematics/Products.v) · [Recursive truncation](../Foundation/Truncation.v) · [Occurrence matching](../Mathematics/Algebra/Factorization.v) · [HIT elimination](../Tests/HIT/Elimination.v) · [HIT protection](../Tests/HIT/Protection.v) · [Equality tactic](equality-elimination.md)

### When the cost comes from applying a lemma

The final proof of the fundamental theorem of arithmetic applies two polymorphic constants. In the [earlier measured revision](https://github.com/hbshim/HoTTM/blob/2ddf95b3043573c4a9eac74cba7cfff580b02470/FundamentalTheoremOfArithmetic.v), its body had 14 expanded syntax nodes and 262,327 universe-instance entries. As a checked example, consider two ways to return a pair of witnesses of that theorem, with the same result type and the same `n` and `gt`.

```coq
(fundamental_theorem_of_arithmetic n gt, fundamental_theorem_of_arithmetic n gt)

let w := fundamental_theorem_of_arithmetic n gt in (w, w)
```

The first client acquired 523,685 abstract levels. The second acquired 261,859, and its compiled object was 8,014,121 bytes instead of 16,287,571. When an argument mathematically needs the same witness twice, express that sharing. When its two uses may instantiate univalence or another transparent dependency independently, test those old choices before identifying them. The public arithmetic development retains its original proof. [Arithmetic theorem and its component lemmas](../Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v)

## Checking a proposed change

If the benefit is unclear, elaborate both proofs of the same statement. Compare the motives, the constructor methods and the property the change should improve. A substantially clearer proof can justify `destruct` on its own. When both proofs read equally well and have comparable cost, keep the established elimination rule.

1. Print the old and proposed declarations with `Set Printing All.` and `Set Printing Universes.` Include the constants used inside their motives. A count of universe parameters alone cannot distinguish a redundant slot from a genuinely independent choice.
2. State the desired universe context with a closed binder such as `@{i m |}`. Compile clients with the levels in both strict orderings. Use a negative client to test a bound that must remain.
3. Check the constructor equation by `refl`, then compare the whole functions at a common old instance, or compare their values on a variable scrutinee with dependent arguments still open. Preserve the order of nested cases. In particular, two applications of function extensionality may use different universe instances of univalence. Retain those independent choices when they determine the old transparent proof.
4. Match the measurement to the claim. For example, a primitive version of `selected_eq` reduced its expanded body from 80 to 68 nodes while increasing its shared body from 31 to 32 nodes. Both proofs had the same universe context, and the named coproduct proof was retained. For compiled-size or performance claims, compare the affected callers' artifacts or compilation times under the same pinned build configuration. For a foundational interface change, recompile downstream modules and run `make -j8 integration` and `make -j8 check-isolated`. [Coproduct proof](../Mathematics/Decisions.v)

Rocq represents a case with the inductive's universe instance, a return predicate and branches. Its type checker infers the sort of the return predicate and checks the elimination restriction, including private inductives. A reference to a polymorphic constant carries an instance of that constant's entire abstract universe context. [Kernel term representation](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/constr.mli#L273-L286) · [Kernel case checking](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/typeops.ml#L524-L557) · [Instantiation of global references](https://github.com/rocq-prover/rocq/blob/V9.1.1/engine/univGen.ml#L137-L171)
