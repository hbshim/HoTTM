# Deriving predicates from inductives

```coq
From HoTTM.Foundation Require Import Equality.

Prod Inductive HProp :=
  carrier :> Type;
  witness : ∏ (x y : carrier), x = y.
```

Here `Prod Inductive` creates the owner module and exports the short type name. For `A : Type`, the generated terminal predicate `HProp.pred A` is written `is_prop A`. It reduces to `∏ (x y : A), x = y`, as does the carrier completion `HProp.carrier_pred A`. Given `P : HProp`, the projection `HProp.witness P` supplies an inhabitant of `is_prop (HProp.carrier P)`. [Foundation declaration](../Foundation/Logic.v)

## Declaration syntax

From `HoTTM.Foundation.BasicTypes` onward, prefix an `Inductive` declaration with `Prod`. Both semicolon-separated fields and named constructor binders use Rocq's own grammar. For example, `Prod Inductive Pair (A B : Type) := | pair (left : A) (right : B).` generates `Pair.pair`, `Pair.left_pred` and `Pair.pred`. Bare fields give projections on the whole structure. Constructor arguments give projections on the corresponding record of arguments, here `Pair.pair.Data`. Declaration attributes precede `Prod`, as in `Monomorphic Prod Inductive`. Universe binders, constructor names, field attributes, and `:>` occupy their usual positions.

The structure, predicates, and any module and exports created by the command share one vernacular transaction. A derivation error releases the new names. Interactive `Back.` undoes the whole command and leaves an enclosing module or section open. For an automatically created owner, `Reset S.` returns to the state before its declaration. Standalone `Derive Predicates S.` accepts an existing eligible inductive and declares its results in the calling module. [Undo and import tests](../Tests/Integration/check-predicate-state.py)

## Choosing the constructor

With several alternatives, each constructor has its own module. For `Prod Inductive Choice := | left (key : Nat) (datum : Fin key) | right (flag : Two).`, the names include `Choice.left.key_pred`, `Choice.left.pred`, `Choice.left.datum_completion` and `Choice.right.flag_admissible`. A literal such as `Choice.right.literal {| flag := Two.one |}` constructs a value of `Choice`. The projection `Choice.right.flag` takes `Choice.right.Data`. Inspect the visible branches with `Print Prod Constructors.` and one inventory with `Print Structure Choice.left.`

For an ordinary inductive, pass the constructor reference to `Derive Predicates`, `Derive Completions` or `Derive Admissibilities`. A type reference is unambiguous when the type has exactly one constructor. Each ordinary derivation writes the full suffix, even for the final field. Use distinct calling modules if two selections would introduce the same names. `Derive Structure Predicates` takes a type reference.

The free calculation uses only field types. For a constructor `c` whose result is `F (r x)`, `F.c.at_index j` retains a final witness `r x = j`. The field-specific `f_completion_at` also retains it. `F.c.pack` transports along that witness. With several dependent indices, the witness compares the index tuples in their iterated dependent sum. [Worked walk example](ProdInductive.md#alternatives-and-indexed-families) · [Examples by feature](examples/README.md#constructor-feature-matrix)

## Inheriting a structure

Use [explicit field lists and `Print Structure`](#naming-and-finding-inherited-fields) to inspect and name the operations available in a child.

A field such as `quiver :> Quiver` in [Category](../Foundation/Category.v) inherits the stored fields of a fully applied registered record. The plugin resolves `Quiver` to `QuiverH` and expands its constructor telescope before checking the remaining fields. The new declaration can use `Obj`, `Hom` and the original name `quiver` immediately.

```coq
From HoTTM.Foundation Require Import Category.

Prod Inductive PointedCategory :=
  category :> Category;
  point : Obj.

Example underlying (P : PointedCategory) :
  Category.Obj (PointedCategory.category P) = PointedCategory.Obj P := refl _.
```

The plugin generates a transparent function `PointedCategory.category` and registers it as a reversible coercion. Apply it as `PointedCategory.category P` or let Rocq insert it. Projection syntax is available for stored fields such as `P.(PointedCategory.point)`. Constructors and literals take only stored fields after the parameters. A reconstructed parent adds no argument to an eliminator branch. Direct recursion can add [induction hypotheses](#recursive-fields). In the [functor equality proof](../Mathematics/CategoryTheory/FunctorCategories.v), each case now binds just the two maps and the two laws. [Flat output and dependent fields](ProdInductive.md#depending-on-the-reconstructed-parent)

| Structure | Stored fields in constructor order | Reconstructed parent |
|---|---|---|
| `Category` | `Obj`, `Hom`, `identity`, `compose`, `left_unit`, `right_unit`, `assoc` | `Category.quiver` |
| `Groupoid` | The seven category fields followed by `inverse`, `left_inverse`, `right_inverse` | `Groupoid.category` |
| `Functor C D` | `map0`, `map1`, `preserves_identity`, `preserves_composition` | `Functor.quiver_morphism` |

Predicates are generated from the complete child telescope. While `QuiverH.pred A` computes to `EndoRelation A`, `Category.Hom_pred A H` packages identity, composition and the witnesses for both unit laws and associativity. The original coercion reconstructs the quiver. The generated [fixed-parent structure](ProdInductive.md#when-a-fixed-parent-structure-is-generated) `CategoryStructure G` presents the remaining data by named projections and derives its own predicates.

Use `#[unflatten] category :> Category` when the constructor must take the category as one argument. The attribute belongs on the inheriting field. Repeated inherited names require [explicit lists on both parents](#sharing-fields-across-parents). Ordinary `Inductive` declarations and coercions to sorts or functions retain their usual behavior. [Inheritance, nesting and computation tests](../Tests/StructureNamespaces/Inheritance.v)

## Which arguments and data belong to a field

For a field `f`, start with the earlier fields that occur free in its checked type. Include the fields needed to type each of those arguments, transitively. This uses the elaborated term, including dependencies under binders and in implicit applications. Dependencies are syntactic. A reducible expression can still mention an argument whose value has no effect on computation.

**Admissibility** takes the dependencies, in declaration order, and returns the declared type of `f`. A term of this type can be supplied as the field.

**Completion** takes those dependencies and a candidate value for `f`. Its result contains every remaining field in original order, including earlier independent fields. With several remaining fields the result is a right-nested HoTTM `Sig`. An independent pair therefore computes to the existing product notation. One remaining field gives its type directly. Zero remaining fields give `One@{Set}`.

For an independent field, completion presents the fiber of projection to its candidate value. For a dependent field, the corresponding projection targets the tuple of its dependencies and the field value. Fixing that tuple leaves precisely the completion data. The usual homotopy fiber also contains an equality to the chosen tuple. Path induction relates this description to the telescope of remaining fields. The generated definitions compute directly with the telescope.

| Command | Constants generated | Arguments and result |
| --- | --- | --- |
| `Prod Inductive S … .` | `S.f_pred` for nonfinal fields, `S.pred` for the last | Completion on its candidate when fields remain, otherwise the declared type on its dependencies. |
| `Derive Structure Predicates S.` | `f_pred` and terminal `pred` | The same field calculation and literal syntax as `Prod Inductive` inside an [explicit owner module](#explicit-owner-modules). |
| `Derive Predicates S.` | `f_pred` | Completion when fields remain, otherwise admissibility, for every field in the calling module. |
| `Derive Completions S.` | `f_completion` | Dependencies and candidate, returning the remaining data. |
| `Derive Admissibilities S.` | `f_admissible` | Dependencies, returning the field's declared type. |

For a [quiver morphism](../Foundation/Quiver.v) `F : QuiverMorphism G H`, `QuiverMorphism.map0 F` acts on objects and `QuiverMorphism.map1 F` acts on arrows. Fixing an object map `u : G → H` leaves just the arrow map to supply. Thus `QuiverMorphism.map0_pred G H u` and `QuiverMorphism.pred G H u` both reduce to `∏ x y : G, QuiverH.Hom G x y → QuiverH.Hom H (u x) (u y)`. [Checked examples](../Tests/Integration/CategoricalAlgebra.v)

The role-specific commands give uniform access to both operations on every field, including a one-field structure. For a `Prod Inductive`, constructors and generated families inherit the binding convention of each retained structure parameter. Parentheses expose an explicit argument, braces insert an implicit argument maximally, and square brackets use ordinary implicit insertion. Field dependencies and completion candidates remain explicit. A completion keeps its candidate argument even when the result is constant in that argument.

On an ordinary inductive, `Derive Structure Predicates` follows the parameter conventions of the inductive for its families and leaves the native projections and constructor alone. The other three standalone derivations make their arguments explicit, including generalized section variables.

### Naming and finding inherited fields

Ask Rocq for the list before extending a structure. The following example uses a public name for the vertices and a local name for the edge family.

```coq
From HoTTM.Foundation Require Import Category.

Print Structure QuiverH.

Prod Inductive WithLoop :=
  quiver ( Vertex ::= Obj; edge := Hom ) :> QuiverH;
  point : Vertex;
  loop : edge point point.

Print Structure WithLoop.
Example underlying (C : WithLoop) : WithLoop.Hom C = QuiverH.Hom C := refl _.
Example child_condition (A : Type) (H : EndoRelation A) :
  WithLoop.Hom_pred A H = (∑ x : A, H x x) := refl _.
Fail Check WithLoop.Obj.
Fail Check WithLoop.edge.
```

The new name goes on the left. For a parent field `mul`, the three entries have these effects.

| Entry | Names available in later fields | Child projection and literal label |
| --- | --- | --- |
| `mul` | `mul` | `mul` |
| `add := mul` | `add` and `mul` | `mul` |
| `add ::= mul` | `add` | `add` |

The plain form `parent :> Parent` still takes all stored fields unchanged. An explicit list must mention each stored field of the immediate parent exactly once, using its current public name. Separate entries with semicolons in parentheses. Write a final semicolon for a singleton such as `(item;)`. Rocq checks fields in the parent's dependent order. Omitted, unknown and repeated sources are errors. Within one parent each public name must also be unique. Names must stay distinct from local fields, aliases, structure parameters and reconstructed parents. The list requires a fully applied registered structure. Use `#[unflatten]` separately for nested data.

If a new name would hide a free reference in the parent application, qualify that reference. For example, use `Family Constants.Carrier` if the list introduces `Carrier`. This keeps the reconstructed parent at the intended type.

Here the query reports `Fields ( Vertex; Hom; point; loop )`. These are the labels for both forms of literal and the inventory for the next inheritance step. The separate `Parent quiver` row identifies a transparent coercion. Its value is reconstructed from the fields. The child predicate for `Hom` includes the chosen point and loop. A public rename changes the corresponding nonterminal predicate name, and the final predicate is still `pred`.

`Print Structure Groupoid.` follows each field to its origins. For example, `Field Hom from Category.Hom from QuiverH.Hom` records two inheritance steps. Each row gives the projection type, the current argument convention, and its generated predicate when present. Read `{x}` as maximally inserted and `[x]` as implicit when followed by more arguments. Use the exported type name or a qualified type such as `Outer.S.S`. The query needs a registered record with projections. Rebuild older libraries to populate their origin and predicate information.

In a field-level `where` on the parent, use the local spelling for the operation. For example, after `then_compose := compose`, a scoped interpretation can use `(then_compose g f)`. A binder in a law can shadow that alias. A qualified projection such as `Category.compose category` still takes the parent. The alias and the field notation both end with the record.

[Checked monoid, binder and notation examples](../Tests/StructureNamespaces/InheritedFields.v) · [Separate importing client](../Tests/StructureNamespaces/InheritedClient.v) · [Proof General insertion and completion](../Infra/emacs/README.md#inherited-fields)

### Sharing fields across parents

In two explicit lists, use the same **public name** to request one stored field. Its first occurrence fixes its position. Each reconstructed parent uses that same argument. A public rename (`::=`) can create or avoid an overlap. An alias (`:=`) leaves the original public name in force. An alias that would hide another field is an error.

In the [small algebra example](../Tests/StructureNamespaces/InheritedFields.v) the abelian group and the monoid both call their operation `mul`. They share only `Obj`.

```coq
Prod Inductive RingLike :=
  additive ( Obj; add ::= mul; zero ::= unit; neg ::= inv; add_assoc ::= assoc;
              zero_add ::= left_unit; add_zero ::= right_unit;
              neg_add ::= left_inv; add_neg ::= right_inv; add_comm ::= comm ) :> AbelianGroup;
  multiplicative ( Obj; mul; unit; assoc; left_unit; right_unit ) :> Monoid;
  distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z).

Example one_carrier (R : RingLike) : AbelianGroup.Obj R = Monoid.Obj R := refl _.
```

Leaving both laws named `assoc` fails. One law is about `add` and the other about `mul`. Rocq checks conversion at each parent constructor argument, with the parameters and preceding fields already supplied. A cumulative inclusion, a coercion or a path between two types cannot stand in for conversion. Implicit argument positions, names and insertion modes must agree. A field inherits a coercion if either parent declares it.

`Print Structure RingLike.` reports `Field Obj from additive (AbelianGroup.Obj) and multiplicative (Monoid.Obj) (coercion)`. A literal supplies `Obj` once. Proof General completes each parent list independently, then offers the common field once when inheriting from the child.

**Sharing a law chooses one witness.** In the [witness test](../Tests/StructureNamespaces/InheritedFields.v), the parents share `base`, `point` and `law : point = point`. Fixing this loop leaves each parent's further witness and the two child laws. The [downstream client](../Tests/StructureNamespaces/InheritedClient.v) renames the loop and retains both origins.

```coq
Example shared_law (s : Shared) : Left.law s = Right.law s := refl _.
Example shared_obligations (A : Type) (x : A) (p : x = x) :
  Shared.law_pred A x p =
    (∑ (u v : p = p) (_ : u = v), p = p) := refl _.
```

With `other ::= law` in the second list, `Separate` stores arbitrary loops `p` and `q`. The laws of the two reconstructed parents compute to `p` and `q` respectively. Neither construction assumes uniqueness of identity proofs.

**The [integer client](../Tests/StructureNamespaces/IntegerSharing.v)** applies the same rule to `carrier` and `carrier_set`. Its additive parent is [`Group`](../Mathematics/Algebra/Groups.v). Its multiplicative parent is a local commutative monoid. The adapter `from_ring` uses [`CommutativeRing` and `integer_ring`](../Mathematics/Arithmetic/FormalDifferences.v), deriving the two additive left laws from commutativity and the right laws.

```coq
Example common_witness (R : Ring) :
  Group.carrier_set R = CommutativeMonoid.carrier_set R := refl _.
Definition integers := from_ring integer_ring.
Example addition : Group.multiply integers = integer_add := refl _.
Example multiplication : CommutativeMonoid.multiply integers = integer_mul := refl _.
Example distribute (x y z : Integer) :
  integer_mul x (integer_add y z) = integer_add (integer_mul x y) (integer_mul x z) :=
  Ring.distrib integers x y z.
```

Run `make -j8 file HOTTM_FILE=Tests/StructureNamespaces/IntegerSharing.v` in the project development shell to check the full adapter, the two associativity witnesses and distributivity.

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

### Recursive fields

At a node of a branching tree the first field chooses a type of positions. The second supplies a subtree at each position. On an existing inductive, the four derivations give the following computations.

```coq
Module Tree.
  Inductive Tree := node { A : Type; children : A → Tree }.
  Derive Structure Predicates Tree.
  Derive Admissibilities Tree.
  Derive Completions Tree.

  Example after_positions (X : Type) : A_pred X = (X → Tree) := refl _.
  Example required (X : Type) : pred X = (X → Tree) := refl _.
  Example allowed (X : Type) : children_admissible X = (X → Tree) := refl _.
  Example complete (X : Type) (k : X → Tree) :
    children_completion X k = One@{Set} := refl _.

  Module Ordinary.
    Derive Predicates Tree.
    Example last (X : Type) : children_pred X = pred X := refl _.
  End Ordinary.
End Tree.
```

The second module gives the two derivations of `A_pred` separate names. Each family uses only the fields of the current constructor. Supplying `k` supplies every subtree as a value. If a later field requires a law about `k`, that law remains in the completion, together with any independent earlier data.

The [tree example](ProdInductive.md#recursive-fields) builds a leaf and a parent and computes with `Tree.Tree_rect`. Its branch receives an induction hypothesis at each position. Induction hypotheses and reconstructed parents contribute no fields to the dependency calculation. For recursion nested in an option or a list, the ordinary branch receives the container alone. The [inheritance examples](../Tests/StructureNamespaces/FlatParents.v) distinguish a recursive occurrence in a stored field from one that disappears when a parent is expanded.

## Scope

The input is a single inductive with unrestricted elimination. Select a constructor with at least one named field for a standalone derivation. Nullary alternatives of `Prod Inductive` have no field families. Indexed completion requires `Equality`. Use bare fields in `Prod Inductive`. Standalone derivation also accepts ordinary Rocq records and named constructor binders. Each field needs a distinct name. Rocq checks strict positivity of recursive occurrences in the resulting constructor and guardedness of recursive definitions. Mutual blocks, coinductives, let-bound fields or parameters, and template-polymorphic inductives are rejected. Field types may live in `Prop`, `Set`, or `Type`. A `Prop`-valued result is exposed in `Set` by cumulativity.

The generator keeps the structure parameters needed by each family. For standalone derivation in a section, Rocq generalizes its section variables normally, and the plugin sets the discharged term arguments to explicit. The source's monomorphic or universe-polymorphic status, ordered universe parameters, and constraints carry over. Building a nested `Sig` can additionally require a universe level bounding a successor or maximum. Rocq infers and minimizes those levels. The generator checks for name collisions within its destination module.

## Structure-owned names

In the three-field `Fresh.Reflexive_Relation` test fixture, the nonterminal families are `type_pred` and `relation_pred`. The terminal family is `pred`, and `witness` projects the stored proof. The same position rule gives `PointedRelation.pred` for the final field `property` below. If a fresh declaration yields `witness_pred`, check the native plugin selected by the current Rocq process. Previously compiled structures already contain their generated constants. [Build and editor setup](build-portability.md#editing-a-proof) · [Executable checks](../Tests/Integration/LivePredicates.v)

Write the structure name once. The type, fields, and generated families can then appear together in ordinary definitions and theorems.

```coq
Prod Inductive PointedRelation (A : Type) :=
  point : A;
  operation : A → A → Type;
  property : ∏ x : A, operation x x.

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

Example diagonal_relation_computes (A : Type) (x : A) :
  @PointedRelation.literal A
    {| point := x; operation := @eq A; property := refl; |} =
  diagonal_relation A x := refl _.
```

In `S.literal {| … |}`, Rocq infers the structure parameters from the record. In `@S.literal p₁ … pₙ {| … |}`, supply every structure parameter in constructor order, including those declared with braces or brackets. Use `_` for a parameter Rocq can infer. Parenthesize compound arguments as in an ordinary explicit application. The final field block supplies the remaining constructor arguments by name.

Both forms require a nonempty block of unqualified stored field names. Each label is checked before constructing the record. Repeated labels, local aliases, reconstructed parents and other defined projections are rejected. Fields may appear in any order, and the final semicolon is optional. Rocq checks the values in declaration order, including dependent fields, holes and nested literals. Omitted fields must be inferable or supplied during the proof. The marker has no kernel declaration. Write `S.literal@{i j}` or `@S.literal@{i j} A` before the block to fix the constructor instance independently of parameter inference. The order, arity and constraints come from the selected constructor, including for `S.c.literal@{i j}`. If a function is also named `S.literal`, parenthesize its reference, as in `(S.literal)` or `(@S.literal@{i j})`, before applying it to a record. [Checked examples](ProdInductive.md#choosing-the-constructor-universes)

### Explicit owner modules

To keep operations and laws beside the projections, open the owner module and declare the record with `Inductive`. The following example uses the fields of [a quiver morphism](../Foundation/Quiver.v). The arrow map depends on the object map.

```coq
From HoTTM.Foundation Require Import Quiver.

Module QuiverMorphism.
  Inductive QuiverMorphism (G H : QuiverH) := {
    map0 : G → H;
    map1 : ∏ x y : G, QuiverH.Hom G x y →
                       QuiverH.Hom H (map0 x) (map0 y)
  }.
  Derive Structure Predicates QuiverMorphism.
  Arguments map0 {G H} _ _.
  Arguments map1 {G H} _ {x y} _.

  Definition identity (G : QuiverH) : QuiverMorphism G G :=
    QuiverMorphism.literal
      {| map0 := id G;
         map1 := λ _ _ f ↦ f |}.
End QuiverMorphism.
Export QuiverMorphism (QuiverMorphism).

Example identity_computes (G : QuiverH) :
  QuiverMorphism.literal {| map0 := id G; map1 := λ _ _ f ↦ f |} =
  QuiverMorphism.identity G := refl _.
```

Both commands register the structure once, when its predicates have been derived successfully. The literal is available immediately, after `End`, and to clients of the compiled library. Use the same prefix that resolves the projections, including a module alias or an enclosing section name while that section is open. The `Export` above makes the short type name available separately. Recompile older libraries that used explicit derivation to record their literal registrations.

For the morphism induced by `u : B → G`, the type `B` alone does not identify the source quiver. Giving both quivers explicitly fixes the type of `map0` before Rocq checks `u`. The arrow map then acts by the identity on each hom-type.

```coq
Definition induce_quiver_morphism {B : Type}
  (G : QuiverH) (u : B → G)
  : QuiverMorphism (induce_quiver G u) G :=
  @QuiverMorphism.literal (induce_quiver G u) G
    {| map0 := u; map1 := (λ _ _ f ↦ f); |}.

Example induce_quiver_morphism_computes {B : Type} (G : QuiverH) (u : B → G) :
  induce_quiver_morphism G u =
  @QuiverMorphism.Build_QuiverMorphism
    (induce_quiver G u) G u (λ _ _ f ↦ f) := refl _.
```

The explicit form expands directly to the constructor application. The [independent conversion check](../Tests/StructureNamespaces/InducedMorphism.v) also verifies that the arrow projection computes with its endpoints implicit.

Explicit derivation leaves the constructor, projections and exports under the author's control. Its structure predicates inherit the retained parameter bindings. Subsequent `Derive Predicates`, `Derive Completions` and `Derive Admissibilities` keep their existing conventions for ordinary inductives and `Prod Inductive` declarations. These three commands alone do not enable literals. [Literal and argument checks](../Tests/StructureNamespaces/Literals.v)

### Projections and exports

Use `witness` for a new final field that stores a defining condition. For example, `ReflexiveRelation.pred R` expresses reflexivity and `ReflexiveRelation.witness r x` supplies the diagonal witness. Final position determines the name `pred`. In the total quiver, `QuiverM.dom a` and `QuiverM.cod a` infer the quiver itself from its arrow. These two projections deliberately override the ordinary explicit-receiver convention.

The default constructor here is `PointedRelation.Build_PointedRelation`, and the dependent eliminator is `PointedRelation.PointedRelation_rect`. An explicit `:= pack …` names the constructor `PointedRelation.pack`. A client can opt into the short constructor and elimination names with `Import PointedRelation(PointedRelation(..)).` Fields and generated predicates stay qualified under this import.

## Modules and sections

At file level or inside a differently named module or functor, `Prod Inductive S` creates `Module S`, closes it, and exports the type and coercions. Inside `Module M` this gives the short type `S` and projection `S.f`. After `End M.`, use `M.S.S` and `M.S.f`, or `Import M.` to recover the shorter spellings. A selective export makes a name available on import. It does not create a constant `M.S`.

To put further definitions beside the fields, open `Module S.` yourself. When the innermost module has the structure's name, the command declares the inductive, projections and predicates directly there. The surrounding file name and section labels do not select an owner. Close and export the module as for an ordinary inductive.

```coq
Module Pointed.
  Section Data.
    Context (A : Type).
    Prod Inductive Pointed := pack point : A.
    Example local_point (x : A) : point (pack x) = x := refl _.
  End Data.
  Definition forget {A} (p : Pointed A) : A := point p.
End Pointed.
Export Pointed (Pointed).

Example forget_point (A : Type) (x : A) :
  Pointed.forget (Pointed.literal {| point := x |} : Pointed A) = x := refl _.
Example explicit_point (A : Type) (x : A) :
  @Pointed.literal A {| point := x; |} = @Pointed.pack A x := refl _.
```

Before the export, the type is `Pointed.Pointed`. The field and predicate are `Pointed.point` and `Pointed.pred`. Inside `Data`, `A` is in scope. After `End Data.`, it becomes the first parameter of both `@Pointed.pack` and `@Pointed.literal`. Add `Export (coercions) Pointed.` for an owner with coercion fields. Earlier versions generated an extra module in the same-name case. Remove one repeated qualifier when migrating such a client.

Rocq forbids starting a module inside a section. Open the matching owner before the first section, as above. While `Data` is open, use `point` or `Data.point` and ordinary record syntax or `Data.literal`. At each `End`, Rocq generalizes the variables used by each declaration. The constructor follows the resulting structure parameters, projections infer all parameters from the receiver, and field binders retain their own conventions. In particular, write `hom {x y : G} : …` to infer the endpoints. Writing `hom : ∏ x y : G, …` leaves them explicit unless an `Arguments` command changes them.

If there is no matching owner, bind the parameters directly on a declaration outside the section, or use ordinary `Inductive` and standalone `Derive Predicates` for unqualified families. [Manual comparison and nested sections](../Tests/StructureNamespaces/Structures.v) · [Compiled clients](../Tests/StructureNamespaces/Client.v) · [Functors and primitive projections](../Tests/Integration/Predicates.v)
