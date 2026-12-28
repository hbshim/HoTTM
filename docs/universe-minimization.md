# Universe inference in HoTTM

The cumulative foundation through `Foundation/Equality.v` has a reviewed universe interface. Later foundations and mathematical developments use ordinary polymorphic declarations and applications. Rocq infers levels for types, proofs and applications of the equality primitives. Name a level when it expresses part of the mathematics or when a specific client or generator needs it. HoTTM exports `Set Universe Polymorphism` and `Unset Universe Minimization ToSet`. [Project settings](../Foundation/BasicTypes.v) · [Equality](../Foundation/Equality.v)

## When an explicit level carries information

| Boundary | Reason |
| --- | --- |
| Sort-polymorphic elimination | The square and cube eliminators distinguish `Type`, `Prop`, `SProp` and the small recursor. An ordinary `Type` binder cannot express this choice. The motive may live strictly above or below the carrier. [Squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v) |
| Displayed paths and higher cells | The universe containing the transport need only bound the base and fiber. The action on the base path must compute at the base instance for the open whiskering comparison. The dependent square and cube have independently sized bases and fibers. [Projection lifts](../Foundation/EqualityAlgebra.v) · [Displayed composition](../Foundation/EqualityAlgebra.v) · [Strictly ordered clients](../Tests/Integration/PrimitiveElimination.v) |
| Quivers and their realizations | The equivalence between indexed and total quiver presentations uses the same chosen object and arrow levels on both sides. A primitive realization has to contain its generating arrows, even though its point constructor stores only vertices. Its dependent path computation must also accommodate the motive. Quiver descent distinguishes the vertex family from the universe of the realization. [Presentations](../Foundation/Equivalence.v) · [Primitive realization](../Foundation/FreeEqualityGroupoid.v) · [Descent](../Mathematics/QuiverRealizations.v) |
| Small representatives and univalence | `Small X` asks for a representative in a specified universe. Local smallness iterates that condition independently of the universe of its depth. Transporting a family indexed by a universe of types requires a common universe for its indices. [Small types](../Mathematics/SmallTypes.v) · [Univalent families](../Mathematics/UnivalentFamilies.v) |
| Classical principles | The excluded-middle axiom quantifies over every instance of its specification, including independently sized negations. Inferring the axiom from an unconstrained use of `LEM` can identify these levels. [Logic](../Foundation/Logic.v) · [Closed clients](../Tests/Integration/MathematicalStructures.v) |
| Generated and external interfaces | The HIT generator chooses the level that contains the stored label telescopes. Predicate and Trocq companion generation read the source declaration's discharged context. The vendored relational backend also specifies bounds for independent data and witnesses, including transfer into smaller targets. [HIT generator](../Infra/TrocqHITTranslation.v) · [Predicate generation](../Infra/plugin/derive_inductive_predicates.ml) · [Trocq clients](../Tests/Trocq) |
| Finite enumerations and concrete rings | Counts and their finite index type share the carrier's chosen universe. The two free auxiliary levels in propositional truncation are fixed there for the uniformly small finiteness and cardinal descriptions. The cyclic subgroup is taken at the ambient group's size. The concrete integer and residue rings retain their original small carrier interface. The residue ring shares one instantiation of its transparent laws across uses. [Finite cardinality](../Mathematics/FiniteTypes.v) · [Integer arithmetic](../Mathematics/Arithmetic/FormalDifferences.v) |

A transparent proof can be sensitive to universe choices on *open* paths even when both versions compute on reflexivity. Check the intended type and the open computation. Use `Set Printing Universes` and `About` after section discharge. A closed client with `i < j` rejects an accidental identification that a use at `Set` would accept. [Kernel and computation tests](../Tests/Integration)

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
  Universes i j t. Constraint Set < i, i < j, j < t.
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
