# Using Trocq in HoTTM proofs

An equality lets you substitute one representation for another throughout a mathematical construction. When you also want the transferred operation to compute, its equivalence supplies the forward and inverse maps. Everything below is available from one import. The examples compile together during `make integration`. [Mathematical manual](HoTTM-manual.md#transfer)

```rocq
From HoTTM Require Import Foundation.
```

## Transfer along an equality

The denial of a coproduct is a pair of refutations. HoTTM already provides this as an equality of types. Rewrite the hypothesis along this equality.

```rocq
Definition refute_denial (P : Type) (denied : ¬ (P + (¬ P))) : Zero.
Proof.
  rewrite (Logic.negated_coproduct_eq_product_of_negations P (¬ P)) in denied.
  exact (denied.2 denied.1).
Defined.
```

After substitution, `denied.1` refutes `P` and `denied.2` refutes that refutation. The same argument occurs in HoTTM’s identification of excluded middle with double-negation elimination. [Logical equivalences](../Foundation/Logic.v)

A named equality proved by `ua.` can carry its computational equivalence. For an operation, Trocq uses the inverse on the input and the forward map on the output. The following equation holds even for a variable operation.

```rocq
Univalence Definition representation {A B : Type} (e : A ≃ B) : A = B.
Proof. ua. exact e. Defined.

Definition change_operation {A B : Type} (e : A ≃ B) (f : A → A) : B → B.
Proof. rewrite (representation e) in f. exact f. Defined.

Example change_operation_computes {A B : Type} (e : A ≃ B) (f : A → A) (b : B) :
  change_operation e f b = e (f (Equiv.inverse e b)) := refl _.
```

`Univalence Definition` registers `representation_equiv` when the proof closes with `Defined.`. For an existing transparent definition with a body of the form `ua e`, use `Trocq Derive Equiv` in its declaring module. For a particular `e`, use `rewrite (ua e) in H.` for direct substitution. If a path is opaque, give the comparison with `ua e` as well. A goal and a hypothesis use the map in opposite directions. [Computational transfer tests](../Tests/Trocq/ComputationalTransfer.v)

```rocq
Example move_hypothesis {A B : Type} (p : A = B) (e : A ≃ B)
  (k : p = ua e) (a : A) : B.
Proof. trocq_path p using e by k in a as b. exact b. Defined.

Example change_goal {A B : Type} (p : A = B) (b : B) : A.
Proof. rewrite p. exact b. Defined.
```

Function extensionality identifies pointwise equality with equality of dependent functions. Rewriting the goal backwards asks for `f ∼ g`. The proof computes to `funext_equiv f g h` on a variable `h`.

```rocq
Definition equal_sections {A : Type} {B : A → Type}
  (f g : ∏ x, B x) (h : f ∼ g) : f = g.
Proof. rewrite <- (funext f g). exact h. Defined.
```

Use `rewrite <- (funext _ _)` when the goal determines both functions. If an argument is determined only by a subexpression, supply it explicitly.

## Substitute in a family

If the family is already given, `transport` expresses the whole argument. For relations `R,S` between possibly different carriers, an equality of relations carries a pair of endpoints with its witness from `RelatedPair R` to `RelatedPair S`. For an endorelation the same substitution carries its reflexivity witness. [Relation pairs and predicates](../Foundation/Relation.v)

```rocq
Definition change_pair {A B : Type} {R S : Relation A B} (p : R = S) :
  RelatedPair R → RelatedPair S := transport (λ T ↦ RelatedPair T) p.

Example change_pair_refl {A B : Type} {R : Relation A B} (w : RelatedPair R) :
  change_pair (refl R) w = w := refl _.

Definition change_reflexivity {A : Type} {R S : EndoRelation A} (p : R = S) :
  ReflexiveRelation.pred R → ReflexiveRelation.pred S :=
  transport (@ReflexiveRelation.pred A) p.
```

## Transfer along a relation

A one-way map can suffice. Given a relation witness with a forward map, use `trocq_relation` on a hypothesis. Given a way back from a target to the goal, `trocq to` can use it to change the goal. A label selects the intended relation when a carrier has several representations.

```rocq
Example move_related {A B : Type} (r : Param10.Rel A B) (a : A) : B.
Proof. trocq_relation r in a as b. exact b. Defined.

Section Choice.
  Context (A B : Type) (back : B → A).
  Local Definition via_B := mkParam01 back.
  Trocq RelatedWith via_B via_B.

  Definition use_target (b : B) : A.
  Proof. trocq to B with via_B. exact b. Defined.
  Example use_target_computes (b : B) : use_target b = back b := refl _.
End Choice.
```

When a theorem mentions independently specified operations, supply their compatibility. Here a fixed-point law for `g` transfers to `f` because they preserve the chosen relation. `Trocq Use` makes those witnesses available to subsequent transfers in the section.

```rocq
Section Operations.
  Context (A B : Type) (e : A ≃ B).
  Local Definition graph_e := equiv_to_param e.
  Context (f : A → A) (g : B → B).
  Context (respects : ∏ (x : A) (y : B), graph_e x y → graph_e (f x) (g y)).
  Trocq Use graph_e respects.

  Definition copy_fixed_points (known : ∏ y : B, g y = y) : ∏ x : A, f x = x.
  Proof. trocq to (∏ y : B, g y = y). exact known. Defined.
End Operations.
```

The [integer arithmetic examples](arithmetic.md#transferring-arithmetic-in-both-directions) use one equivalence in both directions. Ring laws pass from formal differences to signed integers. For division the quotient goes back to formal differences, while the natural remainder stays fixed.

For two dependent families, the additional datum is a map on fibers over related indices. Register that map once. The relation on indices supplies the remaining data for transferring a section. [Dependent transfer](../Tests/Trocq/ComputationalTransfer.v)

```rocq
Section Sections.
  Context (A B : Type) (r : Param44.Rel A B) (F : A → Type) (G : B → Type).
  Context (move : ∏ (a : A) (b : B), r a b → F a → G b).
  Local Definition fibers a b (w : r a b) := mkParam10 (move a b w).
  Trocq Use fibers.

  Definition move_section (s : ∏ a, F a) : ∏ b, G b.
  Proof. trocq_relation r in s as t. exact t. Defined.
End Sections.
```

## Transfer through a datatype

Derive the relation for a new datatype and register the lifting you need. The derived rule lets the relational translator act on a box and compute on its constructor. The constructor example checks the resulting computation.

```rocq
Inductive Box@{u} (A : Type@{u}) : Type@{u} := box (value : A).
#[only(trocq_poly)] Elpi derive Box.
Trocq Use Box_rel44.

Definition change_box {A B : Type} (e : A ≃ B) (v : Box A) : Box B.
Proof. trocq_path (representation e) in v as w. exact w. Defined.

Example change_box_computes {A B : Type} (e : A ≃ B) (a : A) :
  change_box e (box A a) = box B (e a) := refl _.
```

`Trocq Print Translations Box.` displays the registered lifting. Use `Print Assumptions` on a completed proof to inspect its foundations. A full relation between types gives a type equality via `relation_path`. The directional classes also describe transfers requiring only a map, a graph comparison, or a section law. The developer reference gives these classes, their variance under binders, the universe rules, and the limits on automatic datatype derivation. [Trocq developer reference](trocq-architecture.md) · [Datatype tests](../vendor/trocq/tests/inductives/polymorphic.v)
