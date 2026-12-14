# Deriving predicates from inductives

```coq
From HoTTM.Foundation Require Import Equality.

Prod Inductive HProp := {
  carrier :> Type;
  witness : ∏ (x y : carrier), x = y
}.
```

`Prod Inductive` creates the owner module and exports the short type name. For `A : Type`, the generated terminal predicate `HProp.pred A` is written `is_prop A`. It reduces to `∏ (x y : A), x = y`, as does the carrier completion `HProp.carrier_pred A`. Given `P : HProp`, the projection `HProp.witness P` supplies an inhabitant of `is_prop (HProp.carrier P)`. [Foundation declaration](../Foundation/Logic.v)

## Declaration syntax

From `HoTTM.Foundation.BasicTypes` onward, prefix an `Inductive` declaration with `Prod`. Both brace fields and named constructor binders use Rocq's own grammar. For example, `Prod Inductive Pair (A B : Type) := pair (left : A) (right : B).` generates `Pair.pair`, `Pair.left_pred` and `Pair.pred`. Use brace syntax when the fields should also have projections. Declaration attributes precede `Prod`, as in `Monomorphic Prod Inductive`. Universe binders, constructor names, field attributes, and `:>` occupy their usual positions.

The owner module, structure, predicates, and exports share one vernacular transaction. A derivation error releases all their names. Interactive `Back.` undoes the whole command. `Reset S.` returns to the state before the declaration of `S`. Standalone `Derive Predicates S.` still accepts an existing eligible inductive and declares its results in the calling module. [Undo and import tests](../Tests/Integration/check-predicate-state.py)

## Which arguments and data belong to a field

For a field `f`, start with the earlier fields that occur free in its checked type. Include the fields needed to type each of those arguments, transitively. This uses the elaborated term, including dependencies under binders and in implicit applications. Dependencies are syntactic. A reducible expression can still mention an argument whose value has no effect on computation.

**Admissibility** takes the dependencies, in declaration order, and returns the declared type of `f`. A term of this type can be supplied as the field.

**Completion** takes those dependencies and a candidate value for `f`. Its result contains every remaining field in original order, including earlier independent fields. With several remaining fields the result is a right-nested HoTTM `Sig.Sig`. An independent pair therefore computes to the existing product notation. One remaining field gives its type directly. Zero remaining fields give `One.One@{Set}`.

For an independent field, completion presents the fiber of projection to its candidate value. For a dependent field, the corresponding projection targets the tuple of its dependencies and the field value. Fixing that tuple leaves precisely the completion data. The usual homotopy fiber also contains an equality to the chosen tuple. Path induction relates this description to the telescope of remaining fields. The generated definitions compute directly with the telescope.

| Command | Constants generated | Arguments and result |
| --- | --- | --- |
| `Prod Inductive S … .` | `S.f_pred` for nonfinal fields, `S.pred` for the last | Completion on its candidate when fields remain, otherwise the declared type on its dependencies. |
| `Derive Structure Predicates S.` | `f_pred` and terminal `pred` | The same field calculation as `Prod Inductive` inside an explicitly opened owner module, as in `QuiverMorphism`. |
| `Derive Predicates S.` | `f_pred` | Completion when fields remain, otherwise admissibility, for every field in the calling module. |
| `Derive Completions S.` | `f_completion` | Dependencies and candidate, returning the remaining data. |
| `Derive Admissibilities S.` | `f_admissible` | Dependencies, returning the field's declared type. |

The role-specific commands give uniform access to both operations on every field, including a one-field structure. For a `Prod Inductive`, constructors and generated families inherit the binding convention of each retained structure parameter. Parentheses expose an explicit argument, braces insert an implicit argument maximally, and square brackets use ordinary implicit insertion. Field dependencies and completion candidates remain explicit. Standalone derivation on an ordinary inductive retains its explicit interface, including generalized section variables. A completion keeps its candidate argument even when the result is constant in that argument.

## Examples

The table uses the short names from standalone derivation in a section. A `Prod Inductive` declaration uses the same calculation, naming the final predicate `S.pred`.

| Fields | Application | Reduces to |
| --- | --- | --- |
| `x : X`, `y : Y`, `z : Z` | `x_pred u` | `Y × Z` |
| same | `y_pred v` | `X × Z` |
| same | `z_pred w` | `X × Y` |
| `a : A`, `b : B a`, `c : C a b` | `a_pred x` | `∑ y : B x, C x y` |
| same | `b_pred x y` | `C x y` |
| same | `c_pred x y` or `c_admissible x y` | `C x y` |
| same | `c_completion x y z` | `1` |

For a sparse example, take `carrier : Type`, `tag : I`, `family : carrier → Type`, `point : carrier`, and `result : family point`. The last field mentions `family` and `point`. Their types require `carrier`. The field’s declared type is `result_admissible T F x = F x`. Both `S.pred T F x w` and standalone `result_completion T F x w` return the type `I` of the missing tag. The integration suite checks these applications with `refl`, including calls after nested sections close. [Reduction and argument tests](../Tests/Integration/Predicates.v)

## Scope

The input is a single, nonrecursive, unindexed inductive with one constructor, unrestricted elimination, and at least one named field. Both brace syntax and ordinary named constructor binders work. Each field needs a distinct name. Mutual blocks, coinductives, let-bound fields or parameters, and template-polymorphic inductives are rejected. Field types may live in `Prop`, `Set`, or `Type`. A `Prop`-valued result is exposed in `Set` by cumulativity.

The generator keeps the structure parameters needed by each family. For standalone derivation in a section, Rocq generalizes its section variables normally, and the plugin sets the discharged term arguments to explicit. The source's monomorphic or universe-polymorphic status, ordered universe parameters, and constraints carry over. Building a nested `Sig.Sig` can additionally require a universe level bounding a successor or maximum. Rocq infers and minimizes those levels. The generator checks for name collisions within its destination module.

## Structure-owned names

In the three-field `Fresh.Reflexive_Relation` test fixture, the nonterminal families are `type_pred` and `relation_pred`. The terminal family is `pred`, and `witness` projects the stored proof. The same position rule gives `PointedRelation.pred` for the final field `property` below. If a fresh declaration yields `witness_pred`, check the native plugin selected by the current Rocq process. Previously compiled structures already contain their generated constants. [Build and editor setup](build-portability.md#editing-a-proof) · [Executable checks](../Tests/Integration/LivePredicates.v)

Write the structure name once. The type, fields, and generated families can then appear together in ordinary definitions and theorems.

```coq
Prod Inductive PointedRelation (A : Type) := {
  point : A;
  operation : A → A → Type;
  property : ∏ x : A, operation x x
}.

Theorem diagonal {A} (r : PointedRelation A) (x : A) :
  PointedRelation.operation r x x.
Proof. exact (PointedRelation.property r x). Defined.

Derive Admissibilities PointedRelation.
Example field_type (A : Type) (R : A → A → Type) :
  property_admissible A R = (∏ x : A, R x x) := refl _.

Example terminal_predicate (A : Type) (R : A → A → Type) (h : ∏ x : A, R x x) :
  PointedRelation.pred A R h = A := refl _.

Derive Completions PointedRelation.
Example remaining_point (A : Type) (R : A → A → Type) (h : ∏ x : A, R x x) :
  property_completion A R h = A := refl _.

Example completion (A : Type) (R : A → A → Type) :
  PointedRelation.operation_pred A R = (∑ _ : A, ∏ x : A, R x x) := refl _.
```

The command performs the equivalent of `Export PointedRelation(PointedRelation).` and exports the owner's coercions so a `:>` field works on import. A projection infers the structure parameters from its explicit receiver and keeps the binding conventions of any further field arguments. Here the declaration makes `A` explicit in the constructor and generated predicates. The native eliminators keep Rocq’s conventions. Use `@` to supply every argument or a named argument to choose an implicit parameter. Unrelated structures can reuse every field name. [Declarations](../Tests/StructureNamespaces/Structures.v) · [Compiled clients](../Tests/StructureNamespaces/Client.v)

Construct a value by writing the owner once and naming its fields within the braces.

```coq
Definition diagonal_relation (A : Type) (x : A) : PointedRelation A :=
  PointedRelation.literal
    {| point := x; operation := @eq A; property := refl |}.
```

The parser qualifies these labels and hands the record expression to Rocq. Reordering, omitted inferable fields, holes, and nested literals have Rocq’s usual meaning. This spelling requires a nonempty named-field literal for a registered structure. Each label inside it is unqualified. Ordinary records and qualified Rocq literals retain their usual spelling. The marker has no kernel declaration.

Use `witness` for a new final field that stores a defining condition. For example, `ReflexiveRelation.pred R` expresses reflexivity and `ReflexiveRelation.witness r x` supplies the diagonal witness. Final position determines the name `pred`. In the total quiver, `Quiver.dom a` and `Quiver.cod a` infer the quiver itself from its arrow. These two projections deliberately override the ordinary explicit-receiver convention.

The default constructor here is `PointedRelation.Build_PointedRelation`, and the dependent eliminator is `PointedRelation.PointedRelation_rect`. An explicit `:= pack { … }` names the constructor `PointedRelation.pack`. A client can opt into the short constructor and elimination names with `Import PointedRelation(PointedRelation(..)).` Fields and generated predicates stay qualified under this import.

Declare a namespaced structure at file or module level, including inside a module functor. Rocq forbids opening a module inside a `Section`, so put context parameters directly on the declaration. Clients can use the result inside a section. When a declaration itself needs section discharge, use ordinary `Inductive` followed by standalone `Derive Predicates` in that section. [Section, functor and primitive-projection tests](../Tests/Integration/Predicates.v)
