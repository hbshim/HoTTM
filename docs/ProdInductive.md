# A guide to Prod Inductive

## A loop at a chosen vertex

Choose a quiver, a vertex in it and an arrow from that vertex to itself. Inherit the quiver first. Its fields `Obj` and `Hom` are then available by name when you declare the vertex and the arrow.

```coq
From HoTTM.Foundation Require Import Categories.
Local Open Scope eq_scope.

Prod Inductive QuiverWithLoop :=
  pack
    { quiver {| Obj; Hom |} :> QuiverH;
      base : Obj;
      arrow : Hom base base }.

Print Structure QuiverWithLoop.
Print Structure QuiverWithLoopStructure.
Check QuiverWithLoop.pack.
Check QuiverWithLoopStructure.pack.

Definition quiver_with_identity_loop (C : Category) (x : C) : QuiverWithLoop :=
  QuiverWithLoop.literal
    {| Obj := Category.Obj C;
       Hom := Category.Hom C;
       base := x;
       arrow := Category.identity C x |}.

Example read_identity_loop (C : Category) (x : C) :
  (QuiverWithLoop.arrow (quiver_with_identity_loop C x) = Category.identity C x) :=
    refl _.

Example inherited_hom (l : QuiverWithLoop) :
  (QuiverWithLoop.Hom l = QuiverH.Hom l) :=
    refl _.
```

Read **`Hom base base`** as the type of arrows whose two endpoints are `base`. Inside the declaration, **`Hom`** already belongs to this quiver. Outside, write **`QuiverWithLoop.Hom l`** for the same family. The last example checks that forgetting the loop and taking the quiver’s hom-family gives the same result by computation.

**`Print Structure`** lists four stored fields in order, `Obj`, `Hom`, `base` and `arrow`. Thus the *construction* `QuiverWithLoop.pack A H x f` takes four arguments. The *literal* supplies those same fields by name. The *projection* `QuiverWithLoop.quiver` rebuilds the parent from the first two. Supplying `quiver` as a fifth field would duplicate that information. The shorter declaration `quiver :> QuiverH;` inherits the same fields when you keep both names.

This is the pattern of `Prod Inductive`. Give a name to a dependent sequence of data and laws. Rocq makes a single inductive type with one constructor. HoTTM puts the declarations in an **owner module**, sets up arguments and exports, and computes types describing how to supply the fields. Throughout this guide, a **receiver** is the structure value to which a projection is applied.

[Quivers to functors](#from-quivers-to-functors) · [Calling a projection](#calling-a-projection) · [Notation in laws](#which-operation-does-a-law-use) · [Predicates](#what-remains-to-be-supplied) · [Owners and sections](#choosing-an-owner) · [Syntax](#syntax-at-a-glance) · [Diagnostics](#troubleshooting) · [Reproduction](#running-the-examples)

**Reading the examples.** Use Rocq 9.1.1 with `-noinit`. The `rocq` blocks form one file in reading order. `Fail` asks Rocq to check that the following command is rejected. Diagrams marked *schematic* abbreviate existing declarations. The [separate client](examples/ProdInductiveClient.v) checks what survives import. The import above stops at the [Categories stage](../Foundation/Categories.v). An ordinary file importing the whole foundation already has these commands.

**Plugin requirements.** The examples use inherited field lists and `Print Structure`. Run the [version probe](#checking-the-plugin-version) if the parser stops at `{|` in the parent declaration or the query is unknown. The examples require the current plugin even when an older build accepts the shorter declaration.

## From quivers to functors

### QuiverH and QuiverMorphism

In an [indexed quiver](../Foundation/Quiver.v#L71), `EndoRelation A` means `A → A → Type`. Choosing `A` determines what a hom-family *can be*. It does not choose one. A [quiver morphism](../Foundation/Quiver.v#L147) consists of a function on vertices and a function on each hom-type with the corresponding endpoints.

**Source and constructor arguments, schematic.** The right column lists parameters first, then stored fields. There is no parent to expand in either declaration.

| Source, with the owner of the second declaration already open | Effective constructor application |
|---|---|
| `Prod Inductive QuiverH := { Obj :> Type; Hom : EndoRelation Obj }.` | `QuiverH.Build_QuiverH A H` |
| `Prod Inductive QuiverMorphism (G H : QuiverH) := { map0 : G → H; map1 {x y : G} : QuiverH.Hom G x y → QuiverH.Hom H (map0 x) (map0 y) }.` | `QuiverMorphism.Build_QuiverMorphism G H u v` |

`Quiver` abbreviates `QuiverH`. The coercion `QuiverH.Obj` lets `x : G` stand for `x : QuiverH.Obj G`. In `(G → H)%Quiver` the arrow denotes `QuiverMorphism G H`. In the type of `map0` it denotes a function between the vertex types. The constructor takes `v` as a whole function of `x`, `y` and the arrow. The projection inserts the endpoints when you use it.

### A loop in a fixed quiver

A [pointed quiver](#when-a-parent-stays-bundled) supplies a quiver `G` and a vertex `x : G`. A quiver with a chosen loop also supplies `f : QuiverH.Hom G x x`. A morphism `m : QuiverMorphism G H` acts on loops in its source, so we want to fix `G` before choosing the loop. Fixing `x` as well leaves just `QuiverH.Hom G x x`.

The single declaration above gives both constructor signatures, displayed here with explicit arguments.

```text
QuiverWithLoop.pack :
  ∏ (A : Type) (H : EndoRelation A) (x : A), H x x → QuiverWithLoop
QuiverWithLoopStructure.pack :
  ∏ (G : QuiverH) (x : G), QuiverH.Hom G x x → QuiverWithLoopStructure G
```

Use a module alias for the qualified operations and a notation for the type. Both refer to the generated structure. We can use the short spelling in a literal, a projection or a predicate without declaring any fields again.

```rocq
Module LoopIn := QuiverWithLoopStructure.
Notation LoopIn := QuiverWithLoopStructure.
Check LoopIn.base_pred.
Check LoopIn.pred.

Definition underlying_loop (l : QuiverWithLoop) : LoopIn (QuiverWithLoop.quiver l) :=
  @LoopIn.literal (QuiverWithLoop.quiver l)
    {| base := QuiverWithLoop.base l; arrow := QuiverWithLoop.arrow l |}.

Definition identity_loop_in (C : Category) (x : C) : LoopIn C :=
  @LoopIn.literal C {| base := x; arrow := Category.identity C x |}.

Example same_identity_arrow (C : Category) (x : C) :
  LoopIn.arrow (identity_loop_in C x) = QuiverWithLoop.arrow (quiver_with_identity_loop C x) := refl _.
```

The conversion `underlying_loop` takes the loop over the reconstructed quiver. Give `@LoopIn.literal` that quiver explicitly because the vertex type alone does not determine its hom-family. In the other direction, store the fields of `G` and the two fields of the loop. The projections compute even on a variable input.

```rocq
Definition with_loop (G : QuiverH) (l : LoopIn G) : QuiverWithLoop :=
  QuiverWithLoop.pack (QuiverH.Obj G) (QuiverH.Hom G)
    (LoopIn.base l) (LoopIn.arrow l).

Example repacked_arrow (l : QuiverWithLoop) :
  QuiverWithLoop.arrow (with_loop l (underlying_loop l)) =
  QuiverWithLoop.arrow l := refl _.

Example repacked_loop (l : QuiverWithLoop) :
  with_loop l (underlying_loop l) = l.
Proof. destruct l. exact (refl _). Defined.
```

Now apply `map0` to the base and `map1` to the arrow. Both endpoints of the result must be the new base.

```rocq
Definition mapped {G H : QuiverH} (m : QuiverMorphism G H)
    (l : LoopIn G) : LoopIn H :=
  @LoopIn.literal H
    {| arrow := QuiverMorphism.map1 m (LoopIn.arrow l);
       base := QuiverMorphism.map0 m (LoopIn.base l); |}.

Example mapped_id (G : QuiverH) (l : LoopIn G) :
  LoopIn.arrow (mapped (QuiverMorphism.identity G) l) =
  LoopIn.arrow l := refl _.

Definition map_loop (l : QuiverWithLoop) (H : QuiverH)
    (m : QuiverMorphism l H) : LoopIn H :=
  mapped m (underlying_loop l).

Example map_loop_base (l : QuiverWithLoop) (H : QuiverH) (m : QuiverMorphism l H) :
  LoopIn.base (map_loop l H m) = QuiverMorphism.map0 m (QuiverWithLoop.base l) :=
  refl _.
```

In `QuiverMorphism l H`, the source is `QuiverWithLoop.quiver l` by coercion. This is why `underlying_loop l` fits the source of `m` without a transport.

### Choosing the parameters of a literal

The two fields of `mapped` appear in reverse order. The final semicolon is optional. Both forms below check the fields in **declaration order**.

```rocq
Definition as_loop (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
    LoopIn G := LoopIn.literal {| base := x; arrow := f |}.

Example same_loop (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  @LoopIn.literal G {| arrow := f; base := x; |} =
  LoopIn.pack G x f := refl _.
```

* `S.literal` qualifies the labels and lets Rocq infer the parameters of the record. Here `x : QuiverH.Obj G` reveals `G`.
* `@S.literal` takes **all** structure parameters in constructor order, including implicit ones. Write `_` for a parameter Rocq can infer. The plugin applies the constructor to those parameters before checking the dependent fields. Parenthesize compound arguments.

For instance, `u : B → G` specifies a function on vertices. Many quivers have vertex type `B`. To give the source the hom-types induced by `u`, supply that quiver explicitly. The object function is then `u` and the arrow function is the identity on each hom-type.

```rocq
Fail Definition ambiguous {B : Type} (G : QuiverH) (u : B → G) :
    QuiverMorphism (induce_quiver G u) G :=
  QuiverMorphism.literal {| map0 := u; map1 := λ _ _ f ↦ f |}.

Definition induced {B : Type} (G : QuiverH) (u : B → G) :
    QuiverMorphism (induce_quiver G u) G :=
  @QuiverMorphism.literal (induce_quiver G u) G
    {| map0 := u; map1 := λ _ _ f ↦ f; |}.

Example induced_arrow {B : Type} (G : QuiverH) (u : B → G)
    (x y : B) (f : QuiverH.Hom G (u x) (u y)) :
  QuiverMorphism.map1 (induced G u) (x:=x) (y:=y) f = f := refl _.
```

Use a nonempty block with unqualified stored labels. The first label under the owner selects the record. Omitted fields need solutions by inference or as proof obligations. `literal` is syntax, so inspect the constructor with `About` and use the constructor for explicit universe instances. If a real function has this spelling, parenthesize the reference, as in `(S.literal)`. See the [literal regressions](../Tests/StructureNamespaces/Literals.v) for nested literals, module aliases and holes.

### Category, Groupoid and Functor

The next three declarations in [Categories.v](../Foundation/Categories.v#L11) extend the first two. The following *schematic* source uses local operations and suppresses notation. Each row of the right column describes the effective flat declaration at the same point. A line marked `let` contributes a definition in the context of subsequent fields. It consumes no constructor argument.

| Source field | Effective fields or definition, in order |
|---|---|
| **`Category`** · `quiver :> Quiver` | `Obj :> Type`, `Hom : EndoRelation Obj`, then `let quiver := QuiverH.Build_QuiverH Obj Hom` |
| `identity : ∏ x : Obj, Hom x x` | `identity` with the displayed type |
| `compose : ∏ {x y z : Obj}, Hom y z → Hom x y → Hom x z` | `compose` with the displayed type |
| `left_unit`, `right_unit`, `assoc` | For composable arrows, `compose (identity y) f = f`, `compose f (identity x) = f` and `compose (compose h g) f = compose h (compose g f)` |
| **`Groupoid`** · `category :> Category` | `Obj Hom identity compose left_unit right_unit assoc`, then `let category := Category.Build_Category Obj Hom identity (@compose) (@left_unit) (@right_unit) (@assoc)` |
| `inverse : ∏ {x y : Obj}, Hom x y → Hom y x` | `inverse` with the displayed type |
| `left_inverse`, `right_inverse` | `compose (inverse f) f = identity x` and `compose f (inverse f) = identity y` for `f : Hom x y` |
| **`Functor (C D : Category)`** · `quiver_morphism :> QuiverMorphism C D` | `map0 : C → D` and `map1 {x y : C} : QuiverH.Hom C x y → QuiverH.Hom D (map0 x) (map0 y)`, then `let quiver_morphism := QuiverMorphism.Build_QuiverMorphism C D map0 (@map1)` |
| `identity` | For `x : C`, `map1 (Category.identity C x) = Category.identity D (map0 x)` |
| `compose` | For composable `g,f` in `C`, `map1 (Category.compose C g f) = Category.compose D (map1 g) (map1 f)` |

Thus `Category.Build_Category` has seven stored arguments, `Groupoid.Build_Groupoid` ten, and `Functor.Build_Functor` takes `C D` followed by four. In a category `compose` *is* the operation. In a functor `compose` *witnesses preservation* of the operation. The category laws are specified synthetic equalities. Hom-types may have higher equalities. Hom-set truncation, categorical univalence and [further coherence](categorical-equality.md#finite-coherence-and-open-questions) are separate hypotheses.

Fixing the quiver in the production declaration gives `CategoryStructure G`. It stores both operations and all three laws. The [category round trip](../Tests/StructureNamespaces/Inheritance.v#L95) also checks associativity after packing back, with the proof itself held variable.

```rocq
Print Structure CategoryStructure.
Definition category_on_quiver (C : Category) : CategoryStructure (Category.quiver C) :=
  @CategoryStructure.literal (Category.quiver C)
    {| identity := Category.identity C; compose := @Category.compose C;
       left_unit := @Category.left_unit C; right_unit := @Category.right_unit C;
       assoc := @Category.assoc C |}.
Example read_category_identity (C : Category) (x : C) :
    CategoryStructure.identity (category_on_quiver C) x = Category.identity C x :=
  refl _.
```

Use the identity loop to see the distinction between computation and a law. The object of its image computes. Identifying the image arrow with the target identity uses the identity witness of `F`.

```rocq
Section Image.
  Context (C D : Category) (F : Functor C D) (x : C).
  Example mapped_base :
    LoopIn.base (mapped F (identity_loop_in C x)) = Functor.map0 F x := refl _.
  Example mapped_unit :
    LoopIn.arrow (mapped F (identity_loop_in C x)) =
    LoopIn.arrow (identity_loop_in D (Functor.map0 F x)) := Functor.identity F x.
End Image.
```

Here Rocq uses `Functor.quiver_morphism F` to supply the quiver morphism. In a groupoid we can reverse the loop. Following it by its reverse gives the identity loop by the left inverse law. A functor between groupoids preserves reversal by [uniqueness of a left inverse](../Foundation/Categories.v#L55). We compare the arrows at the common base in each case.

```rocq
Definition reverse_loop (G : Groupoid) (l : LoopIn G) : LoopIn G :=
  @LoopIn.literal G
    {| base := LoopIn.base l; arrow := Groupoid.inverse G (LoopIn.arrow l) |}.

Example round_trip (G : Groupoid) (l : LoopIn G) :
    Category.compose G (LoopIn.arrow (reverse_loop G l)) (LoopIn.arrow l) =
    LoopIn.arrow (identity_loop_in G (LoopIn.base l)) :=
  Groupoid.left_inverse G (LoopIn.arrow l).

Example mapped_reverse (E G : Groupoid) (F : Functor E G) (l : LoopIn E) :
    LoopIn.arrow (mapped F (reverse_loop E l)) =
    LoopIn.arrow (reverse_loop G (mapped F l)) :=
  functor_inverse F (LoopIn.arrow l).
```

### Forgetting structure

For a groupoid Rocq can forget inverses and then forget composition. Each step builds its parent from the child's stored fields.

```rocq
Print Coercion Paths Groupoid QuiverH.
Print Coercion Paths Functor QuiverMorphism.
Print Category.quiver.
Print Functor.quiver_morphism.

Example same_homs (G : Groupoid) :
  QuiverH.Hom (Groupoid.category G) = Groupoid.Hom G := refl _.
Example same_product (G : Groupoid) :
  @Category.compose G = @Groupoid.compose G := refl _.
Example same_action (C D : Category) (F : Functor C D) :
  @QuiverMorphism.map1 C D F = @Functor.map1 C D F := refl _.
Fail Check Groupoid.quiver.
```

Even when `refl _` succeeds, a rewrite can look for a particular projection name. Use `change` to expose the form in the rule. For example, the [proof that lifts an isomorphism](../Mathematics/CategoryTheory/Equivalences.v#L19) changes `@Functor.map1 C D F` to `@QuiverMorphism.map1 C D F` before rewriting.

Only the immediate parent's **stored** fields are copied. The route to a quiver is `Category.quiver (Groupoid.category G)`. The defined `Category.quiver` contributes no further `Groupoid.quiver` field. Matching a functor can introduce five names even though it has four stored fields. In [this equality proof](../Mathematics/CategoryTheory/FunctorCategories.v#L45), the third name is a local definition of the underlying morphism, which the proof substitutes.

Do not extrapolate a judgmental equality of whole records from these projection computations. For an arbitrary quiver the following reconstruction needs one constructor case.

```rocq
Fail Definition quiver_eta_by_reduction (G : QuiverH) :
  QuiverH.Build_QuiverH (QuiverH.Obj G) (QuiverH.Hom G) = G := refl _.
Definition quiver_eta (G : QuiverH) :
  QuiverH.Build_QuiverH (QuiverH.Obj G) (QuiverH.Hom G) = G.
Proof.
  destruct G.
  exact (refl _).
Defined.
```

### When a parent stays bundled

In a brace declaration, a binder-free field `p :> P args` is a candidate for flattening. The head must resolve directly to a registered inductive record with projections and the application must account for its parameters. A simple abbreviation such as `Quiver` works. The plugin handles positional arguments, named implicits, inferable implicit parameters and full `@` applications. It does no general reduction or instance search to discover a parent behind an arbitrary expression. A local binder can hide a short global name.

When recognition succeeds, the stored fields replace that slot in the parent's dependent order, even in the middle of a longer declaration. The plugin substitutes the actual parameters into their types and adds the defined projection `p`. A normal `p : P args` remains a single field. A coercion to a sort or function, an unregistered record, or another unrecognized head goes through ordinary Rocq checking. A malformed application can still fail there.

Use `#[unflatten]` to keep an eligible parent as a single **stored** field with a coercion. Compare the constructor inputs for two pointed quivers.

```rocq
Prod Inductive PointedQuiver := { graph {| Obj; Hom |} :> QuiverH; point : Obj }.
Prod Inductive PointedQuiverUnflattened := {
  #[unflatten] graph :> QuiverH;
  point : graph
}.

Example flat_point (A : Type) (H : EndoRelation A) (a : A) :
  PointedQuiver.graph (PointedQuiver.Build_PointedQuiver A H a) =
  QuiverH.Build_QuiverH A H := refl _.
Example bundled_point (G : QuiverH) (x : G) :
  PointedQuiverUnflattened.graph (PointedQuiverUnflattened.Build_PointedQuiverUnflattened G x) = G := refl _.

Fail Prod Inductive Double := { q :> QuiverH; Hom : Type }.
Fail Prod Inductive BadOptOut := { #[unflatten] A :> Type }.
```

With plain inheritance, two parents exposing the same name cause a collision. To [share a field deliberately](derive-predicates.md#sharing-fields-across-parents), give **both** parents explicit lists and choose the same public name. Rocq must be able to use the same argument for both dependent types by conversion, with compatible implicit binders. Use `::=` to keep two fields distinct. A local alias `:=` leaves the public name unchanged.

**Supply only stored fields in a literal.** The inferred form rejects a defined field. The explicit form can silently ignore a recognized parent label when assembling the constructor arguments. In the explicit form, inserting `graph := Q;` after `Hom := H;` in the second example below still produced the quiver built from `A,H`, regardless of `Q`. Treat this as a diagnostic limitation. The corrected construction omits `graph`.

```rocq
Section ParentLabel.
  Context (A : Type) (H : EndoRelation A) (x : A) (Q : QuiverH).
  Fail Check PointedQuiver.literal {| Obj := A; Hom := H; graph := Q; point := x |}.
  Example reconstructed_parent :
    PointedQuiver.graph (@PointedQuiver.literal {| Obj := A; Hom := H; point := x |}) =
    QuiverH.Build_QuiverH A H := refl _.
End ParentLabel.
```

To store the given `Q` itself, use `PointedQuiverUnflattened` with a point of `Q`.

**Coercions and transfer.** A coercion supplies an ordinary term where another type is expected. It establishes no inverse or equivalence. The [category transfer example](../Tests/Integration/LivePredicates.v#L73) separately constructs the graph of `Category.quiver` with `Fun.toParam` and registers it with `Trocq Use`. Its relation on `C,Q` computes to the equality of `Category.quiver C` and `Q`. This registration belongs to the [Trocq bridge](trocq-tutorial.md). Neither `:>` nor exporting coercions performs it.

## Calling a projection

### Reading the generated interface

Use `Locate` to resolve a name, `About` for its type, canonical path and current argument declaration, `Print` for the body or inductive declaration, and `Check @…` to see a function before implicit application. These work on the older baseline too.

```rocq
Locate QuiverH.
About QuiverWithLoop.pack.
About QuiverWithLoop.Hom.
About QuiverWithLoop.arrow.
About LoopIn.arrow.
About QuiverMorphism.map1.
Check @QuiverMorphism.map1.
Check @QuiverMorphism.QuiverMorphism_rect.
Print Category.
Print Groupoid.
Print Functor.
```

For instance, the path of the type is `HoTTM.Foundation.Quiver.QuiverMorphism.QuiverMorphism`. The projection ends in `QuiverMorphism.map1` in the same library. Here is its type with names chosen for readability.

```text
QuiverMorphism.map1 :
  ∏ {G H : QuiverH} (m : QuiverMorphism G H) {x y : G},
    QuiverH.Hom G x y →
    QuiverH.Hom H (QuiverMorphism.map0 m x) (QuiverMorphism.map0 m y)
Arguments QuiverMorphism.map1 {G H} m {x y} _
```

The table condenses the printed `Arguments` lines. Braces mean maximal insertion, square brackets ordinary implicit insertion, and a plain name or `_` an explicit position. Underscores here denote unnamed binders. In source applications `_` instead asks Rocq to find a term.

| Reference | Arguments in order | Value after application |
|---|---|---|
| `QuiverWithLoop.pack` | `A H base arrow` | A quiver with a chosen loop |
| `QuiverWithLoop.Hom` | `l x y` | The inherited type of arrows from `x` to `y` |
| `QuiverWithLoop.arrow` | `l` | An endomorphism at `QuiverWithLoop.base l` |
| `LoopIn.pack` | `G base arrow` | A loop in the given quiver `G` |
| `LoopIn.arrow` | `{G} l` | An endomorphism at `LoopIn.base l` |
| `QuiverH.Obj`, `QuiverH.Hom` | `G`, respectively `G x y` | Vertex and arrow types |
| `QuiverMorphism.Build_QuiverMorphism` | `G H map0 map1` | A morphism from `G` to `H` |
| `QuiverMorphism.map0`, `QuiverMorphism.map1` | `{G H} m x`, respectively `{G H} m {x y} f` | A vertex or arrow of `H` |
| `Category.identity`, `Category.compose` | `C x`, respectively `C {x y z} g f` | An arrow `x → x` or `x → z` in `C` |
| `Category.left_unit`, `Category.right_unit` | `C {x y} f` | The specified unit equality |
| `Category.assoc` | `C {x y z w} h g f` | The specified associativity equality |
| `Groupoid.category`, `Groupoid.compose` | `G`, respectively `G {x y z} g f` | Its category or a composite |
| `Groupoid.inverse`, `Groupoid.left_inverse`, `Groupoid.right_inverse` | `G {x y} f` | The reverse arrow or the indicated law |
| `Functor.quiver_morphism` | `{C D} F` | The underlying quiver morphism |
| `Functor.map0`, `Functor.map1` | `{C D} F x`, respectively `{C D} F {x y} f` | The action on objects or arrows |
| `Functor.identity`, `Functor.compose` | `{C D} F x`, respectively `{C D} F {x y z} g f` | The indicated preservation law |

On a generated projection the structure parameters become maximally implicit, the receiver stays explicit, and later arguments retain the field's convention. Constructors and generated predicates follow the structure's own parameter convention. Native eliminators keep Rocq's conventions. Check for subsequent `Arguments` commands. For example, [`QuiverM.dom` and `QuiverM.cod`](../Foundation/Quiver.v#L67) deliberately make even the receiver implicit.

### How much of the function did I get?

```rocq
Module Binding.
  Local Notation map1 := QuiverMorphism.map1.
  Local Notation "Arrow.map" := QuiverMorphism.map1.
  Section Applications.
    Context {G H : QuiverH} (m : QuiverMorphism G H)
            {x y : G} (f : QuiverH.Hom G x y).
    Set Printing All.
    Print map1.
    Locate "Arrow.map".
    Check map1.
    Check map1 m.
    Check map1 m f.
    Unset Printing All.

    Example named : map1 (G:=G) m (x:=x) (y:=y) f = @map1 G H m x y f := refl _.
    Example via_token : Arrow.map m (x:=x) (y:=y) f = map1 m f := refl _.
    Fail Check Arrow.map (G:=G) m f.
  End Applications.
```

With printing made explicit the successive heads are `@QuiverMorphism.map1 ?G ?H`, `@QuiverMorphism.map1 G H m ?x ?y` and `@QuiverMorphism.map1 G H m x y f`. Maximal insertion introduces holes as soon as that part of the function is reached. To pass the entire arrow action to a constructor, use `@QuiverMorphism.map1 G H m`. This leaves both endpoints universally quantified.

There is a second distinction here. `Print map1` shows an identifier abbreviation for `@QuiverMorphism.map1`. `Locate "Arrow.map"` shows a quoted notation for `(@QuiverMorphism.map1 _ _)`. The leading implicit positions are already occupied in that interpretation. The later `x,y` remain available after the receiver. Use `@map1` or the canonical projection for explicit arguments. A quoted terminal after `@` cannot serve as that reference.

Compare two fields of exactly the same mathematical type.

```rocq
  Prod Inductive Action := {
    quiver {| Obj; Hom |} :> QuiverH;
    now {x y : Obj} : Hom x y → Hom x y;
    later [x y : Obj] : Hom x y → Hom x y
  }.
  Section Insertion.
    Context (a : Action) {x y : a} (f : Action.Hom a x y).
    Example partial : Action.later a = @Action.later a := refl _.
    Example instant : (Action.now a : Action.Hom a x y → Action.Hom a x y) =
      @Action.now a x y := refl _.
    Example full : Action.later a f = @Action.later a x y f := refl _.
  End Insertion.
End Binding.
```

`[x y]` waits for another argument. `Action.later a` is still a family, while `Action.now a` has already selected two endpoints to infer. Writing `∏ x y : Obj, …` with ordinary binders would require supplying them explicitly.

## Which operation does a law use?

### Seven small tests

Inside a declaration, look first at the binders introduced to the left. Flattening brings the **local operations** into scope. It also binds a reconstructed parent for explicit projections. It does not insert a parent into a later law. These tests introduce the aliases themselves so they work independently of what a particular revision of `Categories.v` exports.

```rocq
Declare Scope loop_scope.
Delimit Scope loop_scope with loop.

Module FieldLaws.
  Import Category (Hom).
  Local Notation "Hom.compose" := Category.compose.
  Local Notation "Hom.identity" := Category.identity.
  Local Notation map0 := QuiverMorphism.map0.
  Local Notation map1 := QuiverMorphism.map1.
```

Use the first four expressions as the left side of the inverse law for `f : Hom x y`. In the last three, `f : Hom C x y` and the required arrow goes from `map0 x` to `map0 y` in `D`.

| Expression in a later field | Result | What Rocq applies |
|---|---|---|
| `compose (inverse f) f` | Works | Local `compose {x y z} g f` |
| `Hom.compose (inverse f) f` | Fails | The quoted projection expects a category first |
| `Hom.compose category (inverse f) f` | Works | The reconstructed category fills that position |
| `Category.compose category (inverse f) f` | Works | The same projection written directly |
| `map1 f` | Works | Local `map1 {x y} f` shadows the identifier abbreviation |
| `map1 quiver_morphism f` | Fails | The first explicit argument of the local field must be an arrow |
| `QuiverMorphism.map1 quiver_morphism f` | Works | The qualified projection accepts the reconstructed morphism |

Here are the tests, grouped so that the successful alternatives share binders. These are small comparison records, with only the fields needed for the tests.

```rocq
  Fail Prod Inductive MissingReceiver := {
    category {| Obj; Hom; identity; compose; left_unit; right_unit; assoc |} :> Category;
    inverse : ∏ {x y : Obj}, Hom x y → Hom y x;
    witness : ∏ {x y : Obj} (f : Hom x y), Hom.compose (inverse f) f = identity x
  }.
  Prod Inductive CheckReceivers := {
    category {| Obj; Hom; identity; compose; left_unit; right_unit; assoc |} :> Category;
    inverse : ∏ {x y : Obj}, Hom x y → Hom y x;
    bare : ∏ {x y : Obj} (f : Hom x y), compose (inverse f) f = identity x;
    dotted : ∏ {x y : Obj} (f : Hom x y), Hom.compose category (inverse f) f = identity x;
    direct : ∏ {x y : Obj} (f : Hom x y), Category.compose category (inverse f) f = identity x
  }.

  Fail Prod Inductive ExtraReceiver (C D : Category) := {
    quiver_morphism {| map0; map1 |} :> QuiverMorphism C D;
    witness : ∏ {x y : C} (f : Hom C x y), map1 quiver_morphism f = map1 f
  }.
  Prod Inductive CheckMaps (C D : Category) := {
    quiver_morphism {| map0; map1 |} :> QuiverMorphism C D;
    witness : ∏ {x y : C} (f : Hom C x y),
      map1 f = QuiverMorphism.map1 quiver_morphism f
  }.
```

The same seven outcomes hold in handwritten flat records. Here is the flat counterpart of `CheckMaps`. The defined field supplies the receiver without adding a constructor argument.

```rocq
  Module Flat.
    Inductive CheckMaps (C D : Category) := {
      map0 : C → D;
      map1 {x y : C} : QuiverH.Hom C x y → QuiverH.Hom D (map0 x) (map0 y);
      quiver_morphism : QuiverMorphism C D :=
        @QuiverMorphism.Build_QuiverMorphism C D map0 (@map1);
      witness : ∏ {x y : C} (f : Hom C x y),
        map1 f = QuiverMorphism.map1 quiver_morphism f
    }.
  End Flat.
```

Removing both identifier abbreviations leaves the functor results unchanged. `Local` controls how far an alias is visible. Its **syntax** determines whether an ordinary field binder can shadow it. With the global dotted interpretation, `Hom.compose _ (inverse f) f` still fails here. A local `Hom x y` does not determine a category with all its remaining laws. To refer to another category, use its projection explicitly, as in `Category.compose D`.

### Composition during and after the declaration

HoTTM [reserves `∘`](../Foundation/Notations.v#L68) at level 50, left associative. Attach the interpretation to the field that introduces the operation. The fresh scope in this example makes the lifetime visible even when the imported library already supplies composition in `category_scope`.

```rocq
  Local Open Scope loop_scope.
  Prod Inductive Inverses := {
    category :> Category
      where "g ∘ f" := (compose g f) : loop_scope;
    inverse : ∏ {x y : Obj}, Hom x y → Hom y x;
    left_inverse : ∏ {x y : Obj} (f : Hom x y), inverse f ∘ f = identity x;
    right_inverse : ∏ {x y : Obj} (f : Hom x y), f ∘ inverse f = identity y
  }.

  Fail Definition expired (C : Category) {x y z : C}
      (g : Hom C y z) (f : Hom C x y) : Hom C x z := (g ∘ f)%loop.
```

The `where` interpretation is available to subsequent fields and ends with the record. Keeping the scope open or writing `%loop` cannot revive it. A different interpretation, such as function composition, can still parse. Inspect `Locate "∘".` and the elaborated term. To preserve the dotted spelling of the laws, bind the tokens to the local fields for that same interval.

```rocq
  Prod Inductive Dotted := {
    category :> Category
      where "Hom.compose" := compose : loop_scope
        and "Hom.identity" := identity : loop_scope;
    inverse : ∏ {x y : Obj}, Hom x y → Hom y x;
    witness : ∏ {x y : Obj} (f : Hom x y), Hom.compose (inverse f) f = Hom.identity x
  }.
```

Outside the record, either fix a particular category in a section or supply a separate interpretation that can infer a category from typed arrows. The last declaration below is available to importing clients.

```rocq
  Section WithCategory.
    Context (C : Category).
    Local Infix "∘" := (Category.compose C) : loop_scope.
    Example fixed {x y z : C} (g : Hom C y z) (f : Hom C x y) :
      g ∘ f = Category.compose C g f := refl _.
  End WithCategory.
End FieldLaws.

Notation "g ∘ f" := (Category.compose _ g f) : loop_scope.
Locate "∘".
```

In ordinary category code use the existing `category_scope` or `(g ∘ f)%cat`. The [client](examples/ProdInductiveClient.v) uses `%loop` and `%cat` on the same arrows, also through a groupoid. `%function` and `%Quiver` select different compositions. If several interpretations compete, spelling out `Category.compose C g f` settles both the operation and its receiver.

## What remains to be supplied?

A field predicate is a **type**. It may contain operations as well as proofs. Its name comes from position, and its arguments come from dependencies. The last field gets `S.pred`. Every other field `f` gets `S.f_pred`.

1. Start with the earlier fields used in the checked type of `f`. Add the fields needed to type those dependencies, transitively. This calculation sees implicit arguments and occurrences under binders.
2. If these dependencies and `f` account for all the fields, the predicate takes just the dependencies and returns the **type of `f`**.
3. Otherwise it takes the dependencies **and a candidate for `f`**. It returns all the remaining fields, including earlier independent ones, in their original order. A single remaining field gives its type directly. Several form a right-nested dependent sum (`Sig`).
4. Prepend the structure parameters needed to type the resulting family. Reconstructed parents are expanded in this calculation. They take no slots.

In a quiver, fixing the vertices leaves the hom-family. Conversely, given the vertices, the type of the last field is exactly the type of a hom-family. For a morphism the same two calculations meet at the type of the arrow map.

```rocq
Example choose_vertices (A : Type) : QuiverH.Obj_pred A = EndoRelation A := refl _.
Example type_of_homs (A : Type) : QuiverH.pred A = EndoRelation A := refl _.
Fail Check QuiverH.Hom_pred.

Section MorphismFields.
  Context (G H : QuiverH) (u : G → H).
  Example after_objects :
    QuiverMorphism.map0_pred G H u =
    (∏ x y : G, QuiverH.Hom G x y → QuiverH.Hom H (u x) (u y)) := refl _.
  Example type_of_action :
    QuiverMorphism.pred G H u = QuiverMorphism.map0_pred G H u := refl _.
End MorphismFields.
```

### The same Hom in a category

In `Category` the hom-family has moved from last to second. Given `A` and a candidate `H : EndoRelation A`, what turns them into a category? First choose identities and composition, then supply the two unit laws and associativity. Here is the entire calculation, with explicit endpoint arguments to the variable `m`.

```rocq
Example category_data (A : Type) (H : EndoRelation A) :
  Category.Hom_pred A H =
    (∑ (i : ∏ x : A, H x x)
       (m : ∏ x y z : A, H y z → H x y → H x z)
       (_ : ∏ (x y : A) (f : H x y), m x y y (i y) f = f)
       (_ : ∏ (x y : A) (f : H x y), m x x y f (i x) = f),
       ∏ (a b c d : A) (h : H c d) (g : H b c) (f : H a b),
         m a b d (m b c d h g) f = m a c d h (m a b c g f)) := refl _.
```

This is usable data. Extract the five components from an existing category, feed them to the flat constructor and read back the composition.

```rocq
Definition structure_on (C : Category) :
    Category.Hom_pred (Category.Obj C) (Category.Hom C) :=
  (Category.identity C, (@Category.compose C, (@Category.left_unit C,
    (@Category.right_unit C, @Category.assoc C)))).

Definition assemble (A : Type) (H : EndoRelation A) (s : Category.Hom_pred A H) :=
  @Category.Build_Category A H s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.

Example read_compose (C : Category) :
  @Category.compose (assemble _ _ (structure_on C)) = @Category.compose C := refl _.
```

For a groupoid the corresponding `Groupoid.Hom_pred A H` continues through inversion and its two laws. The inherited associativity field now has `Groupoid.assoc_pred`, whereas its predicate in `Category` was `Category.pred`.

### Why even the last predicate can take a candidate

Associativity uses composition and the hom-family, independently of the choice of identities. Hence `Category.pred A H m a` takes a candidate associator `a` and returns the missing identity operation and both unit laws. For a functor, preservation of composition is independent of preservation of identity. Supplying the former still leaves the latter.

```rocq
Print Category.pred.
Print Functor.pred.
Fail Check Category.assoc_pred.
Check Groupoid.assoc_pred.

Section Preservation.
  Context (C D : Category) (F : Functor C D).
  Example both_laws :
      Functor.map1_pred C D (Functor.map0 F) (@Functor.map1 C D F) :=
    (Functor.identity F, @Functor.compose C D F).
  Example still_needed :
      Functor.pred C D (Functor.map0 F) (@Functor.map1 C D F) (@Functor.compose C D F) :=
    Functor.identity F.
End Preservation.
```

For `QuiverWithLoop`, choosing `Obj := A` and `Hom := H` leaves a vertex and an endomorphism there. Once we choose the vertex `x`, the last predicate reduces to `H x x`.

The computation in `LoopQuestions.remaining_loop` below presents the remaining data as a dependent sum. The named structure over the same quiver presents equivalent data. The following maps and inverse laws exhibit the equivalence. Only the predicate reduces to the sum by computation. The flat bundle lets the quiver vary, as in `∑ G : QuiverH, LoopIn G`.

```rocq
Definition loop_pair (G : QuiverH) (l : LoopIn G) :
    QuiverWithLoop.Hom_pred (QuiverH.Obj G) (QuiverH.Hom G) :=
  @Sig.pair G (λ x ↦ QuiverH.Hom G x x) (LoopIn.base l) (LoopIn.arrow l).
Definition pair_loop (G : QuiverH) (p : ∑ x : G, QuiverH.Hom G x x) : LoopIn G :=
  LoopIn.pack G p.1 p.2.
Example recover_loop (G : QuiverH) (l : LoopIn G) :
    pair_loop G (loop_pair G l) = l.
Proof. destruct l. exact (refl _). Defined.
Example recover_pair (G : QuiverH) (p : ∑ x : G, QuiverH.Hom G x x) :
    loop_pair G (pair_loop G p) = p.
Proof. destruct p. exact (refl _). Defined.

Definition loop_sigma_equiv (G : QuiverH) :
    QuasiInvertibleMap (LoopIn G) (∑ x : G, QuiverH.Hom G x x) :=
  @QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ (loop_pair G) (pair_loop G)
    (λ l ↦ (recover_loop G l)⁻¹%_eq) (recover_pair G).

Definition quiver_with_loop_equiv :
    QuasiInvertibleMap QuiverWithLoop (∑ G : QuiverH, LoopIn G).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ l ↦ @Sig.pair QuiverH LoopIn (QuiverWithLoop.quiver l) (underlying_loop l))
    (λ p ↦ with_loop p.1 p.2) (λ l ↦ (repacked_loop l)⁻¹%_eq) _).
  intros [G l]. destruct G. destruct l. exact (refl _).
Defined.
```

To ask the same question of every field, derive a uniform family in a module of your choice. `Derive Admissibilities` always gives the field type. `Derive Completions` always takes a candidate, returning `One@{Set}` when nothing remains. `Derive Predicates` uses the conditional rule above with `f_pred` even for the last field. These commands declare names in the **calling** module. They do not create an owner, change projections or enable literals by themselves.

```rocq
Module LoopQuestions.
  Derive Admissibilities QuiverWithLoop.
  Derive Completions QuiverWithLoop.
  Derive Predicates QuiverWithLoop.
  Section AtVertex.
    Context (A : Type) (H : EndoRelation A) (x : A) (f : H x x).
    Example remaining_loop : QuiverWithLoop.Hom_pred A H = (∑ y : A, H y y) := refl _.
    Example required : arrow_admissible A H x = H x x := refl _.
    Example finished : arrow_completion A H x f = One@{Set} := refl _.
    Example last : arrow_pred A H x = QuiverWithLoop.pred A H x := refl _.
  End AtVertex.
End LoopQuestions.
```

See [Deriving predicates](derive-predicates.md#which-arguments-and-data-belong-to-a-field) for sparse dependencies and the relation with fibers.

### When a fixed-parent structure is generated

For a single named flattened parent and at least one other stored field, look for `SStructure` beside `S` with `Print Structure SStructure.` The outer parameters keep their order and binding conventions. The parent is the next explicit parameter. The remaining fields keep their order, dependencies and laws. Inherited names and local aliases refer to projections of that parameter while the fields are checked. They add no fields to the companion. An explicit constructor name such as `pack` stays qualified in each owner. The default constructor is `SStructure.Build_SStructure`.

- Put the parent first when possible. A later parent can move to the parameters when its type is independent of earlier fields and its name cannot capture an earlier reference. The check conservatively skips earlier field notations and syntactic name overlaps.
- A plain stored parent or `#[unflatten]` contributes no flattened parent. A wrapper with no further fields has no companion. With two or more flattened parents, including shared fields, the flat declaration alone remains available. No parent is selected and shared data is stored once.
- A matching open owner receives the companion inside that module. An open section cannot contain a new module, so no companion is generated there. A visible name conflict produces a warning and leaves the flat declaration usable. The generated declaration does not trigger further generation.

## Choosing an owner

| Declaration style | Automated | Left to the author |
|---|---|---|
| Standalone `Prod Inductive S` | Open `S`, declare and flatten, configure constructor and projection arguments, derive predicates, register literals, close `S`, export the short type and coercions | Use qualified projections. Choose a different style if operations must go inside `S`. |
| `Module S.` then `Prod Inductive S` | Same field processing, arguments, predicates and literals in the already open owner | Add operations, close the module, choose exports |
| Ordinary brace `Inductive S` then `Derive Structure Predicates S.` | Rocq's ordinary record, then the structure predicates and literal registration | Supply a namespace, set arguments as desired and choose exports. A record-valued coercion remains bundled. |
| Named constructor binders without braces | Constructor and generated families for named arguments | There are no record projections or record literals. Use braces when these are needed. |

### Standalone or matching module

Standalone `Prod Inductive QuiverWithLoop` effectively performs `Export QuiverWithLoop (QuiverWithLoop).` and `Export (coercions) QuiverWithLoop.` The owner has closed by the next command. `QuiverWithLoop` is the short spelling of `QuiverWithLoop.QuiverWithLoop`. `QuiverWithLoop.pack`, `QuiverWithLoop.QuiverWithLoop_rect` and `QuiverWithLoop.arrow` are still qualified. To bring the constructor and eliminators into scope selectively, use `Import QuiverWithLoop (QuiverWithLoop(..)).`

Inside an enclosing module, a different structure name creates a nested owner. A selective export controls visibility upon import. It creates no new constant at the shorter path.

```rocq
Module Walks.
  Prod Inductive Mark (G : QuiverH) := { point : G }.
End Walks.
Fail Check Walks.Mark.
Check Walks.Mark.Mark.
Check Walks.Mark.point.

Module ShortNames.
  Import Walks.
  Check Mark.
  Import QuiverWithLoop (QuiverWithLoop(..)).
  Check pack.
  Check QuiverWithLoop_rect.
  Fail Check arrow.
End ShortNames.
```

To keep operations beside the projections, open the module yourself. This is how [`QuiverMorphism.identity` and `QuiverMorphism.compose`](../Foundation/Quiver.v#L147) belong to the same module as `QuiverMorphism.map1`. The command compares the **innermost module** with the type name. A matching file name or section label alone is insufficient. A differently named enclosing functor works like any other surrounding module.

### Generalization at End

Rocq forbids opening a module inside a section. Open the matching owner first, or put the parameters on the declaration outside the section. In this example the inner section fixes a vertex. Only the variables actually used survive discharge.

```rocq
Module ArrowAt.
  Section Graph.
    Context {G : QuiverH} (unused : G).
    Section Endpoint.
      Context (x : G).
      Fail Prod Inductive Endpoint := { endo : QuiverH.Hom G x x }.
      Prod Inductive ArrowAt := pack { endo : QuiverH.Hom G x x }.
      Example inside (f : QuiverH.Hom G x x) :
        endo (Endpoint.literal {| endo := f |}) = f := refl _.
    End Endpoint.
    Check @pack.
  End Graph.
  Definition forget {G : QuiverH} (x : G) (a : ArrowAt x) :
    QuiverH.Hom G x x := endo a.
End ArrowAt.
Fail Check ArrowAt.
Export ArrowAt (ArrowAt).

About ArrowAt.pack.
About ArrowAt.endo.
About ArrowAt.pred.
Example discharged (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  @ArrowAt.literal G x {| endo := f; |} = @ArrowAt.pack G x f := refl _.
```

Inside `Endpoint` only the arrow is supplied. After `End Endpoint.`, `@pack` takes `x` and the arrow. After `End Graph.` the printed conventions are `ArrowAt.pack {G} x endo`, `ArrowAt.endo {G x} a` and `ArrowAt.pred {G} x`. The section label no longer forms part of the path. Before the selective export the type is `ArrowAt.ArrowAt`. For an explicit owner with coercions, add `Export (coercions) S.` if clients should inherit those coercions.

### Ordinary Inductive and explicit derivation

Here is the fixed-quiver example `LoopIn` written with ordinary `Inductive`. Inspect `arrow` before changing its argument convention.

```rocq
Module ManualLoop.
  Inductive ManualLoop (G : QuiverH) := {
    base : G;
    arrow : QuiverH.Hom G base base
  }.
  Derive Structure Predicates ManualLoop.
  About arrow.
  Arguments base {G} _.
  Arguments arrow {G} _.
End ManualLoop.
Export ManualLoop (ManualLoop).

Example manual_loop (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  ManualLoop.arrow (@ManualLoop.literal G {| base := x; arrow := f |}) = f := refl _.
```

Immediately after derivation, `arrow G m` still has Rocq's explicit `G`. The two `Arguments` commands give the projections the same receiver convention as `LoopIn`. The explicit derivation uses the structure's retained parameter conventions for its predicates. Standalone derivations on an ordinary inductive give explicit arguments, including generalized section variables. On a `Prod Inductive` they preserve the retained parameter conventions.

Here is an ordinary record whose parent stays bundled even after derivation. The two selective exports let an importing client use the short type and the coercion independently of the projection names.

```rocq
Module ManualPoint.
  Inductive ManualPoint := { graph :> QuiverH; point : graph }.
  Derive Structure Predicates ManualPoint.
End ManualPoint.
Export ManualPoint (ManualPoint).
Export (coercions) ManualPoint.

Example ordinary_parent (G : QuiverH) (x : G) :
  ManualPoint.graph (ManualPoint.Build_ManualPoint G x) = G := refl _.
Fail Check ManualPoint.Hom.
```

### Mixed parameter conventions and universes

```rocq
Module Parameters.
  Prod Inductive Family {A : Type} [B : Type] (R : A → B → Type) := make {
    first : A; second : B; witness : R first second
  }.
  About Family.make.
  About Family.witness.
  About Family.pred.
  Example all (A B : Type) (R : A → B → Type) (a : A) (b : B) (w : R a b) :
    @Family.literal A B R {| witness := w; |} = Family.make R a b w := refl _.
End Parameters.
```

The constructor starts with `{A} [B] R`, the projection with `{A B R}` and an explicit receiver, and the predicate with `{A} [B] R` followed by `first second`. Here the type of `w` determines the omitted fields. For a fully explicit literal, `A B R` all precede the braces.

```rocq
Set Printing Universes.
About Category.
About Category.Hom_pred.
About Functor.
Unset Printing Universes.

Section Levels.
  Universes i j.
  Constraint i < j.
  Example large_homs (C : Category@{i j}) : QuiverH@{i j} := C.
  Example large_objects (G : Groupoid@{j i}) : Category@{j i} := G.
End Levels.
```

With levels renamed, `Category@{o h}` lives in `Type@{max(o+1,h+1)}`. Objects live at `o` and hom-types at `h`. Neither ordering is required. `Functor` takes two such pairs of levels. Derivation preserves the source universe context and can add levels to accommodate dependent sums. Here `Category.Hom_pred@{o h k}` has result in `Type@{k}` with `o ≤ k` and `h ≤ k`. Let Rocq infer instances in ordinary applications. Inspect the discharged declaration before writing an explicit instance.

## Checking the plugin version

The comparison point here is the repository revision `3aedf765`, which already supports matching owners, literals and default flattening. The working sources examined for this guide also contain [field lists](../Infra/plugin/inherited_fields.ml), [`Print Structure`](../Infra/plugin/structure_query.ml) and handling of [effective implicit names](../Infra/plugin/structure_inheritance.ml#L61). These are separate capabilities. Presence in source or success on an old imported declaration cannot establish which native code is loaded in an editor. Test a fresh declaration in the process in question.

The **version probe** below is a separate file. It can be run before compiling the guide. Its first test asks whether the name `U` survives flattening when the rest of the type does not depend on it. The later tests need the inventory and field-list commands. Check that `MarkedStructure` lists only `point` and `loop` to verify automatic generation in this process.

```coq standalone
From HoTTM.Foundation Require Import Categories.

Prod Inductive Parent := { op {U : Type} (X : Type) : Type }.
Prod Inductive Child := {
  parent :> Parent;
  use : ∏ X : Type, op (U:=X) X
}.
Example named_index (c : Child) (X : Type) :
  Child.op c (U:=X) X = @Child.op c X X := refl _.
About Child.op.

Print Structure QuiverH.
Print Structure QuiverMorphism.
Print Structure Category.
Print Structure Groupoid.
Print Structure Functor.

Prod Inductive Marked := {
  graph {| edge := Hom; Vertex ::= Obj; |} :> QuiverH;
  point : Vertex;
  loop : edge point point
}.
Print Structure Marked.
Print Structure MarkedStructure.
Fail Check Marked.edge.
Fail Check Marked.Obj.
Fail Prod Inductive Missing := { q {| Obj |} :> QuiverH }.
Example after_renaming (M : Marked) : Marked.Hom M = QuiverH.Hom M := refl _.
Example remaining_loop (A : Type) (H : EndoRelation A) :
  Marked.Hom_pred A H = (∑ x : A, H x x) := refl _.

Example identity_token (C : Category) (x : C) : (id x)%cat = Category.identity C x := refl _.
Example inverse_token (G : Groupoid) {x y : G} (f : Category.Hom G x y) :
  (f⁻¹)%cat = Groupoid.inverse G f := refl _.
Local Open Scope category_scope.
Example equality_inverse (A : Type) (x y : A) (p : x = y) :
  p⁻¹%_eq = Eq.inv p := refl _.
Example function_identity (C : Category) (x : C) :
  (id C)%function x = x := refl _.
```

**Observed difference.** On `3aedf765` the parent accepts `U`, but the child declaration above stops at `Wrong argument name U.` In that case use the fully explicit local application `@op X X` and external application `@Child.op c X X`. These let you choose the index without relying on its printed name. After this explicit declaration, `About Child.op.` shows `c {_} _` on the older build and `c {U} _` on the newer one, with scope annotations omitted here. The newer source build accepts the named call both inside and outside the child. The projection's **receiver** remains explicit in both versions.

A later `Arguments` command on a parent affects subsequent flattening. Earlier children keep their own argument conventions. For a renamed implicit, inspect the child with `About`, especially if another binder could capture the name. See [the named-index and partial-application checks](../Tests/StructureNamespaces/InheritedFields.v#L73).

The current [category declarations](../Foundation/Categories.v#L11) use field-level `where` and separate `%cat` interpretations of `id`, composition and inversion. The older file spells the laws using local operations or explicit projections and uses `1` for the category identity notation. The guide uses qualified identities and inverses in portable code.

When both operations are in scope, write `(f⁻¹)%cat` for a groupoid arrow and `p⁻¹%_eq` for an equality. Likewise, distinguish `(id x)%cat` from `(id C)%function`. If the object type leaves the category undetermined, use `Category.identity C x`.

### Reading the inventory

Here is an abridged transcript of `Print Structure Groupoid.` The `Fields` row is the constructor and literal inventory. The origin chain explains how the second field arrived. `Parent` is a defined projection.

```text
Fields {| Obj; Hom; identity; compose; left_unit; right_unit; assoc; inverse; left_inverse; right_inverse |}
Field Hom from Category.Hom from QuiverH.Hom
  Groupoid.Hom : ∏ g0 : Groupoid, EndoRelation g0
  Arguments g0 _ _
  Predicate Groupoid.Hom_pred
…
Parent category (coercion)
  Groupoid.category : Groupoid → Category
  Arguments g0
```

For an explicit inherited list write the **new name on the left**. Include every stored field of the immediate parent exactly once, in any order. The parent field order still determines the result. A final semicolon is allowed.

| Entry for the parent field `Hom` | In subsequent fields | Public child label |
|---|---|---|
| `Hom` | `Hom` | `Hom` |
| `edge := Hom` | `Hom` and `edge` | `Hom` |
| `edge ::= Hom` | `edge` | `edge` |

Thus `Marked` has `Vertex Hom point loop` in that order. `Vertex` replaces `Obj` even in the public predicate name `Marked.Vertex_pred`. The local alias `edge` may appear in a later law or a field-level `where`. An inner binder can shadow it. It has no independent projection, literal slot or predicate.

To inherit from `Marked` with another list, specify all four names `Vertex Hom point loop`, omitting the defined `graph` and the temporary alias. Qualify global names in parent arguments if a new label would capture them. A list requires a fully applied registered parent and cannot be combined with `#[unflatten]`. [Separate importing examples](../Tests/StructureNamespaces/InheritedClient.v)

With the optional [Proof General support](../Infra/emacs/README.md#inherited-fields), process the import, then put point just before `:> QuiverH` in the unprocessed declaration. `C-u M-x hottm-pg-insert-structure` inserts the list. Inside a closed list the same command fills in missing entries. It considers each list separately, so a field used in the first parent remains available in the second. Without the prefix it inserts a literal.

### Choosing what two parents share

In the [integer ring example](../Tests/StructureNamespaces/IntegerSharing.v), the additive group and multiplicative monoid share `carrier` and `carrier_set`. Their operations have different names, `add` and `mul`, and each has its own associativity proof. Both projections of `carrier_set` compute to the very same witness. The [independent witness example](../Tests/StructureNamespaces/InheritedFields.v) shows the difference between storing one loop and storing two on an arbitrary type.

In the additive list, read `add ::= multiply` and `add_assoc ::= associative` as names for the child's operations and laws. In the multiplicative list, write `mul ::= multiply` and `mul_assoc ::= associative`. If both lists leave `associative` unchanged, each would require the same witness for laws about two different operations. Rocq rejects that declaration. Use `Print Structure Ring.` in the integer client to inspect both origins of each shared field.

## Syntax at a glance

These are *schematic* forms. Replace the names and ellipses with declarations or terms in your context.

| Task | Form |
|---|---|
| Declare a record, choosing its constructor | `Prod Inductive S (A : Type) := pack { x : A; witness : P x }.` |
| Let Rocq name the constructor | `Prod Inductive S := { … }.` gives `S.Build_S` |
| Use named constructor binders only | `Prod Inductive S (A : Type) := pack (x : A) (y : A).` |
| Choose the owner explicitly | `Module S.` … `Prod Inductive S … .` … `End S.` `Export S (S).` |
| Expose an owner's coercions | `Export (coercions) S.` |
| Register an existing record in its owner | `Inductive S … .` then `Derive Structure Predicates S.` |
| Store, inherit or keep a coercing parent bundled | `p : P`, `p :> P`, `#[unflatten] p :> P` |
| Give a field its own implicit binder | `act {x : A} (y : B x) : C x y` |
| Bind an operation in later fields | `where "g ∘ f" := (compose g f) : category_scope` |
| Construct by label | `S.literal {\| x := a; witness := w \|}` or `@S.literal A {\| witness := w; x := a; \|}` |
| Project and inspect | `S.x s`, `s.(S.x)`, `Check @S.x.`, `About S.x.`, `Print S.S.` |
| Fix the flattened parent | `Print Structure SStructure.`, `@SStructure.literal G {\| x := a \|}` |
| Inspect a generated family | `Print S.x_pred.`, `Print S.pred.` |
| Inspect newer field metadata | `Print Structure S.` or `Print Structure Outer.S.S.` |

**Accepted shape.** Use one nonrecursive, unindexed inductive with one constructor, unrestricted elimination, and at least one distinctly named stored field. Attributes precede `Prod` and the usual universe binders follow the type name. Field types may inhabit `Prop`, `Set` or `Type`. A `Prop` result is exposed in `Set` by cumulativity. Mutual blocks, coinductives, template polymorphism, anonymous fields, user-supplied local definitions and let-bound parameters are outside this interface. The generated parent definitions are handled specially. For sums or recursive data use ordinary `Inductive`. Use an ordinary dependent sum for an existential or a total space. [Shape checks](../Tests/Integration/Predicates.v#L166) · [Choosing structures](mathematical-structures.md)

## Troubleshooting

The diagnostics below are excerpts from isolated checks. Pretty-printing, scopes and fresh variable names can change the surrounding text.

| Diagnostic or symptom | Cause and correction |
|---|---|
| `The term "inverse x y f" has type "Hom y x" while it is expected to have type "Category".` | `Hom.compose` was bound to the global projection. Use `compose (inverse f) f` or `Category.compose category (inverse f) f`. |
| `The term "quiver_morphism" has type "(C → D)%Quiver" while it is expected to have type "QuiverH.Hom C ?x ?y".` | A local field already supplies the operation. Use `map1 f` or `QuiverMorphism.map1 quiver_morphism f`. |
| `Wrong argument name G (possible names: x y).` | The quoted `Arrow.map` has leading holes. Use `QuiverMorphism.map1 (G:=G) m f`. For a lost field index see the [version probe](#checking-the-plugin-version). |
| `Prod Inductive cannot open a module inside a section.` | Put `Module S.` before the section or put its parameters on a standalone declaration. |
| `The reference Outer.Mark was not found in the current environment.` | Use `Outer.Mark.Mark` for the type, or `Import Outer.` and use `Mark`. |
| `Prod Inductive field collision: Hom.` | A field already occurs in the inherited list. Reuse it, rename it where supported, or bundle the parent. |
| `Missing inherited fields: Hom.` | List both `Obj` and `Hom` for `QuiverH`, or omit the entire list. |
| `#[unflatten] requires a registered, fully applied structure coercion.` | Remove the attribute from a sort or use it on an eligible parent. |
| `QuiverMorphism.literal expects 2 structure parameters before the fields.` | Give `@QuiverMorphism.literal G H` both parameters, or use the inferred form. |
| `Use an unqualified field name inside a structure-qualified literal.` | After `QuiverH.literal` write `Hom := H`, leaving off the second owner. |
| `Repeated field QuiverH.Obj.` | Supply each stored label at most once. |
| `No local fields allowed in a record construction.` | Supply the flat fields and omit the reconstructed parent. See the [explicit-form caveat](#when-a-parent-stays-bundled). |
| `The reference QuiverH.Hom_pred was not found` | `Hom` is last in `QuiverH`. Use `QuiverH.pred`. In `Category` use `Category.Hom_pred`. |
| `Required library ProdInductiveGuide matches several files in path` | The scratch directory and Dune both contain the guide. Use the two narrow library paths below. |
| `Derive Predicates: expected exactly one constructor.` | Use an ordinary sum declaration for alternatives. Predicate derivation expects a single telescope. |
| A scope opens but composition applies an arrow as a function | Check `Locate "∘".` A field interpretation has ended, or a different scope wins. Use `%cat` with the imported category notation, or define a client interpretation. |

A parse error can happen before `Fail` takes effect. For example, remove one quiver argument from the explicit literal in `induced` in a disposable file to see the arity diagnostic. For a failed declaration, first isolate the earliest error. The generated module and families are part of one command. A failure can therefore leave all the expected names absent. [Undo and failure checks](../Tests/Integration/check-predicate-state.py)

## Running the examples

Start at the repository root in an isolated checkout. Enter `nix develop`, then run the following in that shell. Only the prefix through `Categories` is needed. The [existing extractor](examples/check_examples.py) concatenates the `coq` and `rocq` blocks without the standalone probe. The two compiler invocations run in different processes. The final kernel command checks the importing library and its dependencies.

```sh
work=$(mktemp -d)
(
  set -eu
  make -j3 file HOTTM_FILE=Foundation/Categories.v
  python3 docs/examples/check_examples.py docs/ProdInductive.md > "$work/ProdInductiveGuide.v"
  cp docs/examples/ProdInductiveClient.v "$work/"
  cd "$work"
  set -- -Q "$DUNE_BUILD_DIR/default/Infra" HoTTM.Infra \
         -Q "$DUNE_BUILD_DIR/default/Foundation" HoTTM.Foundation \
         -Q . HoTTM.docs.examples
  for file in ProdInductiveGuide.v ProdInductiveClient.v; do
    rocq compile -q -noinit "$@" "$file"
  done
  rocq check -silent "$@" HoTTM.docs.examples.ProdInductiveClient
)
```

The client prints four `Closed under the global context` reports, including the identity-law example and the full calculation of `Category.Hom_pred`. A successful silent kernel check exits with status zero. In a checkout with the full backend prepared, [Dune](examples/dune) also extracts the guide and compiles the client as part of the documentation tests. The narrow target is `docs/examples/ProdInductiveClient.vo`.

To check the newer features separately, extract just the `coq standalone` block in [Checking the plugin version](#checking-the-plugin-version). Use the same shell and temporary directory.

```sh
awk '/^```coq standalone$/ {emit=1; next} /^```$/ {emit=0} emit' docs/ProdInductive.md > "$work/Features.v"
test -s "$work/Features.v"
rocq repl -q -noinit -batch -R "$DUNE_BUILD_DIR/default" HoTTM -l "$work/Features.v"
```

On the older baseline the named implicit fails before the queries are reached. To check one capability independently, keep the import and its declarations in a fresh file. For instance, the five `Print Structure` queries need only the import. If a new process and a long-running editor disagree, compare the native plugin and the compiled libraries they actually load. Replaying text alone cannot replace an already loaded OCaml plugin.

## Maintainer appendix

Follow `Prod Inductive Functor` from source to a client.

1. [The vernacular command](../Infra/plugin/prod_inductive_namespace.mlg#L47) takes Rocq's parsed declaration, detects the owner and stages the commands with their syntax states. [The field-list grammar](../Infra/plugin/inherited_fields.ml#L14) is active during this parse. A standalone declaration stages the module opening, declaration, closing and selective exports as one transaction.
2. [Parent recognition](../Infra/plugin/structure_inheritance.ml#L36) resolves `QuiverMorphism C D`. [Expansion](../Infra/plugin/structure_inheritance.ml#L210) reads the checked constructor telescope, substitutes `C,D`, recovers argument conventions and produces `map0`, `map1` and the defined `quiver_morphism`. Rocq elaborates the following laws in that context. The plugin leaves the user's later expressions alone. With [local aliases](../Infra/plugin/structure_inheritance.ml#L401), Rocq first checks those definitions and the plugin substitutes them away before generating projections. For the [fixed parent](../Infra/plugin/structure_inheritance.ml#L309), the inherited names refer to projections of the supplied morphism.
3. [Argument registration](../Infra/plugin/prod_inductive_namespace.mlg#L18) adjusts the constructor and projection prefixes and runs again on section discharge. [Derivation](../Infra/plugin/derive_inductive_predicates.ml#L134) validates the shape and opens the checked telescope. [The family calculation](../Infra/plugin/derive_inductive_predicates.ml#L92) computes dependencies, packages the remaining fields and retains needed parameters. The [explicit commands](../Infra/plugin/predicate_command.mlg#L9) use the same calculation.
4. [Literal registration and parsing](../Infra/plugin/structure_literal.ml#L21) associate the owner with the inductive. [Explicit construction](../Infra/plugin/structure_literal.ml#L72) emits a constructor application. [The structure query](../Infra/plugin/structure_query.ml#L26) combines stored origins and predicate names with current Rocq types, argument information and coercions.

For changes to this code, start with [owners and section discharge](../Tests/StructureNamespaces/Structures.v), [client visibility](../Tests/StructureNamespaces/Client.v), [inheritance and conversion](../Tests/StructureNamespaces/Inheritance.v), [field aliases and capture](../Tests/StructureNamespaces/InheritedFields.v), [literals](../Tests/StructureNamespaces/Literals.v) and [predicate edge cases](../Tests/Integration/Predicates.v). A fresh declaration exercises the generator. A separately compiled client exercises persistence and imports.
