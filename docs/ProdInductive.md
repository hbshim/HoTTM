# Programming with `Prod Inductive`

Suppose a table has keys of type `K`. Each key `k` has its own type of admissible values, `V k`. An entry must store a key together with a value of the right type. There are two natural ways to work with an entry. Given a complete entry, we can ask for its key. Given just a key, we can ask what we still need to supply.

An ordinary Rocq record answers the first question with a projection. We can answer the second by writing a type family ourselves. That is easy for two fields. It becomes delicate when one field determines the types of several others, when some earlier fields are independent, or when we extend the record with new operations and laws.

`Prod Inductive` derives both interfaces from one declaration. It also gives the fields a namespace, provides syntax for constructing values by name and lets one declaration include the fields of another. The resulting structure is a Rocq inductive type. Its elimination and computation rules come from Rocq.

The first part develops [declarations](#declaring-a-structure), [literals](#constructors-and-literals) and [projections](#calling-a-projection). The second part uses [inheritance](#inheriting-fields), [field notation](#field-notation) and [predicates](#generated-predicates) to construct larger structures. We then use [recursive fields](#recursive-fields) to build trees and [indexed families](#alternatives-and-indexed-families) to track the length of a walk. A [worked example](#a-worked-example-with-operations-and-laws) brings these features together. For lookup, go directly to the [language reference](#language-reference).

## Declaring a structure

The examples use the following environment. [`BasicTypes`](../Foundation/BasicTypes.v#L9) loads the plugin before declaring the dependent sum `Sig`. `Equality` adds the equality used in the examples. We will import the structures needed for a later example when we reach it.

```rocq
From HoTTM.Foundation Require Import Equality.
Local Open Scope eq_scope.
```

Read `A → B` as `A -> B`, `∏ x : A, B` as `forall x : A, B` and `λ x ↦ t` as `fun x => t`. In the open equality scope, `refl x` is the reflexivity proof for `x = x`. These are library conventions. You can use ordinary Rocq binders and arrows in a `Prod Inductive` declaration.

The examples build on one another. A command prefixed by `Fail` is an executable negative example. It succeeds when Rocq rejects the command under test. Excerpts of imported declarations, schematic syntax and output are identified separately.

### Parameters and dependent fields

```rocq
Prod Inductive Entry (K : Type) (V : K → Type) := make
  key : K;
  value : V key.
```

The position of a name determines its role. Before `:=`, `K` and `V` are **parameters**. Every entry in the same table can have type `Entry K V`. After the optional constructor name, `key` and `value` are **stored fields**. Two entries of that type can store different keys and therefore values of different types.

A field is in scope throughout the declarations that follow it. In `value : V key`, the name `key` stands for the key we are about to store. Once we have an entry `e`, the expression for that same key is `Entry.key e`. Consequently `Entry.value e` has type `V (Entry.key e)`.

```rocq
Definition new_entry (K : Type) (V : K → Type) (k : K) (v : V k) : Entry K V :=
  Entry.make K V k v.

Example read_value (K : Type) (V : K → Type) (k : K) (v : V k) :
  Entry.value (new_entry K V k v) = v := refl _.
```

The name `make` after `:=` names the constructor. Omitting it gives `Entry.Build_Entry`. The constructor takes the parameters first, then one argument per stored field in declaration order. In `read_value`, Rocq reduces the projection of a constructor application to `v`. This is why reflexivity works.

### What the command provides

Here is an ordinary Rocq implementation of the part of the interface we have used, together with the two generated field predicates. The enclosing `Ordinary` module lets us compare the declarations side by side.

```rocq
Module Ordinary.
  Module Entry.
    Inductive Entry (K : Type) (V : K → Type) := make {
      key : K;
      value : V key
    }.

    Arguments key {K V} _.
    Arguments value {K V} _.

    Definition key_pred (K : Type) (V : K → Type) (k : K) := V k.
    Definition pred (K : Type) (V : K → Type) (k : K) := V k.
  End Entry.
  Export Entry (Entry).
End Ordinary.
```

The inner module lets different structures use the same field names. The selective export allows the type to be written `Entry K V` while the projection is still `Entry.key`. The `Arguments` commands let Rocq infer `K` and `V` when you apply a projection. The plugin arranges all three conventions automatically. It exports the coercions of a standalone declaration as well.

Why do the two definitions at the end have the same body? Given `k`, what remains to complete the entry is a value of type `V k`. That is `key_pred`. The type of the final field, given the key it depends on, is also `V k`. That is `pred`. We will [extend the entry](#parameterized-parents) and see [how the two calculations diverge](#what-remains-to-be-supplied).

The ordinary declaration creates a distinct type. Writing the same definitions by hand does not register it for the plugin's literal syntax, structure queries or inheritance. Later we will see how to [register an existing record](#registering-an-existing-record).

### Inspecting the result

```rocq
Print Structure Entry.
About Entry.make.
Check @Entry.value.
Print Entry.Entry.
Check @Entry.Entry_rect.
```

Use `Print Structure` for a summary of the interface. Its `Fields` line is the list of labels available for construction. The following lines pair each projection with its argument convention and generated predicate. Here is an abridged transcript.

```text
Fields ( key; value )
Field key
  Entry.key : ∏ {K : Type} {V : K → Type}, Entry K V → K
  Arguments {K} {V} e
  Predicate Entry.key_pred
Field value
  Entry.value : ∏ {K : Type} {V : K → Type} (e : Entry K V), V (Entry.key e)
  Arguments {K} {V} e
  Predicate Entry.pred
```

`About Entry.make.` shows the constructor and its argument conventions. `Check @Entry.value.` exposes the projection before implicit application. The qualified name `Entry.Entry` in `Print` names the inductive inside its module. The eliminator `Entry.Entry_rect` follows Rocq's usual conventions.

### Constructor binders and branch records

When you only need a constructor and generated predicates, name its arguments directly.

```rocq
Prod Inductive Bounds (A : Type) := | bounds (start : A) (stop : A).
Check Bounds.bounds.
Check Bounds.start_pred.
Check Bounds.pred.
Fail Check Bounds.start.
Fail Print Structure Bounds.
```

In the binder form the projections belong to a separate record of constructor arguments. Try `Print Structure Bounds.bounds.` and `Check Bounds.bounds.start.` The original predicate names remain available on `Bounds`. The [walk example](#alternatives-and-indexed-families) shows how to use the record and construct a value by name.

In the constructor form, write a leading `|` before the constructor. Rocq permits a separate `|` between uniform and nonuniform parameters. Uniform parameters stay fixed in recursive occurrences. Both groups contribute parameters to the generated interface. The optional `: Type` specifies the result sort.

```rocq
Prod Inductive Split (X : Type) | (Y : Type) : Type :=
  | split (lhs : X) (rhs : Y).
Check Split.split.
```

You can also give the entire constructor type explicitly. Name each product binder, since each becomes the source of a predicate name.

```rocq
Prod Inductive ExplicitPair (A : Type) :=
  | pair : ∏ (first second : A), ExplicitPair A.
Check ExplicitPair.first_pred.
Check ExplicitPair.pred.
```

A field declaration rejects the parameter separator. See [declaration limits](#declaration-limits) for the checks applied after parsing.

## Constructors and literals

For a small record, an application of the constructor is usually easy to read. With several arguments of similar types, a call can typecheck even when two arguments are accidentally interchanged. A **literal** associates each supplied term with a field name.

### Positional and named construction

```rocq
Section Entries.
  Context (K : Type) (V : K → Type) (k : K) (v : V k).

  Definition positional : Entry K V := Entry.make K V k v.
  Definition named_entry : Entry K V :=
    Entry.literal {| key := k; value := v |}.
  Definition explicit_entry : Entry K V :=
    @Entry.literal K V {| value := v; key := k; |}.

  Definition ordinary_literal : Entry K V :=
    {| Entry.key := k; Entry.value := v |}.

  Example expanded : named_entry = ordinary_literal := refl _.
  Example same_entry : named_entry = positional := refl _.
  Example reordered : explicit_entry = positional := refl _.
End Entries.
```

A positional call follows the declaration order. In a literal, write the structure name once and use unqualified labels inside `{| … |}`. Rocq checks the fields in declaration order even when `value` appears before `key`. A trailing semicolon is optional.

| Form | How parameters are supplied |
|---|---|
| `Entry.make K V k v` | Follow the constructor's `Arguments` declaration. |
| `Entry.literal {\| key := k; value := v \|}` | Rocq infers the parameters from the fields. |
| `@Entry.literal K V {\| key := k; value := v \|}` | Give every parameter, including implicit ones, before the block. Use `_` for a parameter Rocq can infer. |

For an ordinary record without a universe annotation, the inferred form qualifies the labels and hands the resulting record expression to Rocq, as illustrated by `ordinary_literal`. The explicit form builds a constructor application with parameters already in place. That distinction will matter when [a field leaves a parameter ambiguous](#when-inference-needs-help).

Both forms check every label against the stored fields of the named structure before arranging the values. Use a nonempty block and supply each stored label at most once. A module alias works as a qualifier too. Within a section, a projection can identify the registered record when the qualifier is the section name. The marker `literal` is syntax. Parenthesize a reference such as `(S.literal)` or `(@S.literal@{i})` to call an ordinary function with that name.

### Choosing the constructor universes

The two `@` signs have independent roles. A leading `@` supplies all the structure parameters. An instance immediately after `.literal` fixes the constructor universes in the order shown by `About Entry.make.` Here the key type fits in both `i` and `j`. We choose `j` for the key and `i` for its value in both forms.

```rocq
Section EntryLevels.
  Universes i j. Constraint i < j.
  Context (K : Type@{i}) (V : K → Type@{i}) (k : K) (v : V k).
  Example inferred_levels :
    Entry.literal@{j i} {| key := k; value := v |} = Entry.make@{j i} K V k v := refl _.
  Example explicit_levels :
    @Entry.literal@{j i} K V {| value := v; key := k |} = Entry.make@{j i} K V k v := refl _.
  Fail Check @Entry.literal@{j} K V {| key := k; value := v |}.
End EntryLevels.
```

An annotated literal applies the constructor directly. Without a leading `@`, Rocq fills in its parameter holes from the fields. The same rule applies to an [existing registered record](#registering-an-existing-record) and to a [selected branch](#universe-parameters).

The dependent sum `Sig@{u} A B` has a single level for both the base and the family. Its constructor `Sig.pair` infers the type and family. Both predicates compute to the fiber over the first coordinate. The second field is all that remains to complete the first, and its type depends on the first.

```rocq
Example dependent_entry@{u} (A : Type@{u}) (B : A → Type@{u}) (x : A) (y : B x) :
  @Sig.literal@{u} A B {| pr2 := y; pr1 := x |} = (x, y) := refl _.
Example dependent_fiber (A : Type) (B : A → Type) (x : A) :
  Sig.pr1_pred A B x = Sig.pred A B x := refl _.
```

### Omitting fields and filling holes

Rocq can infer an omitted field from a later field whose type mentions it. Here `w : R a b` determines both `first` and `second`. The second example deliberately leaves `witness` as a goal. The proof uses the `refine` syntax of the imported tactic environment. The parameter `{A}` is maximally implicit and `[B]` is an ordinary implicit parameter. We will examine the difference under [partial application](#partial-application).

```rocq
Module Parameters.
  Prod Inductive Family {A : Type} [B : Type] (R : A → B → Type) := make
    first : A;
    second : B;
    witness : R first second.

  Section Values.
    Context (A B : Type) (R : A → B → Type) (a : A) (b : B) (w : R a b).

    Example inferred_fields :
      @Family.literal _ _ R {| witness := w |} = Family.make R a b w := refl _.

    Definition by_steps : Family R.
    Proof.
      refine '(@Family.literal A B R {| first := a; second := b |}).
      exact w.
    Defined.
  End Values.

  About Family.make.
  About Family.witness.
  About Family.pred.
End Parameters.
```

The constructor starts with `{A} [B] R`. The projection starts with `{A B R}` followed by the structure value. The predicate retains `{A} [B] R` and takes the two fields it depends on. In a proof, `refine` exposes unresolved fields as goals. A completed `Definition` must resolve every omitted field.

### Nested literals and fields with arguments

We can store an entry together with a function that revises its value at the same key. A field expression can itself be a literal. For a field with arguments, put the binders on the left of `:=`.

```rocq
Prod Inductive Update (K : Type) (V : K → Type) :=
  entry : Entry K V;
  change (x : V (Entry.key entry)) : V (Entry.key entry).

Definition keep (K : Type) (V : K → Type) (k : K) (v : V k) : Update K V :=
  @Update.literal K V
    {| entry := @Entry.literal K V {| key := k; value := v |};
       change x := x |}.
```

Because `entry` is the first field, `Entry.key entry` is available in the type of `change`. The inner labels belong to `Entry`. The outer `change x := x` supplies one field, just as `change := λ x ↦ x` would.

## Calling a projection

Write `Entry.key e` or `e.(Entry.key)` to select the key of an entry. The structure parameters are maximally implicit on generated projections. You supply the structure value explicitly. A field with binders, such as `change` in `Update`, then takes its own arguments.

```rocq
Example apply_change {K : Type} {V : K → Type} (u : Update K V)
    (x : V (Entry.key (Update.entry u))) :
  Update.change u x = @Update.change K V u x := refl _.
```

### Partial application

The difference between `{A}` and `[A]` appears when you stop applying a projection partway through.

```rocq
Prod Inductive Reader :=
  now {A : Type} (x : A) : A;
  later [A : Type] (x : A) : A.

Example partial (r : Reader) : Reader.later r = @Reader.later r := refl _.
Example instant (r : Reader) (A : Type) :
  (Reader.now r : A → A) = @Reader.now r A := refl _.
Example full (r : Reader) (A : Type) (x : A) :
  Reader.later r x = @Reader.later r A x := refl _.
```

| Field binder | What happens after the structure value |
|---|---|
| `(A : Type)` | Supply `A` explicitly. |
| `{A : Type}` | Rocq inserts a hole for `A` immediately. The expected type can determine it, as in `instant`. |
| `[A : Type]` | Rocq waits for another argument. In `partial` the projection still accepts the type and the value. |

Use `About S.f.` to see the current argument names, especially after an `Arguments` command. `Set Printing All.` followed by `Check S.f.` shows inserted arguments. Restore normal printing with `Unset Printing All.`

## Structures as parameters

A parameter can itself be a structure. This is particularly useful for maps. Both the domain and the codomain belong in the type of a map, while its actions on the underlying data belong in its fields.

```rocq
From HoTTM.Foundation Require Import Category.
```

For this example we need just two [declarations from the library](../Foundation/Quiver.v). A quiver consists of a type of vertices `Obj` and a type of arrows `Hom x y` for each ordered pair of vertices. The abbreviation `EndoRelation A` means `A → A → Type`. A map of quivers sends vertices to vertices and each arrow to an arrow between their images.

### Default constructors and field binders

The following excerpt shows the declarations already provided by the import, with the surrounding module omitted. Assume `QuiverH` is already in scope when declaring `QuiverMorphism`.

```rocq excerpt
Prod Inductive QuiverH :=
  Obj :> Type;
  Hom : EndoRelation Obj.

Prod Inductive QuiverMorphism (G H : QuiverH) :=
  map0 : G → H;
  map1 {x y : G} : QuiverH.Hom G x y →
                   QuiverH.Hom H (map0 x) (map0 y).
```

The mark `:>` asks Rocq to use `QuiverH.Obj` as a coercion to a sort. It makes `x : G` stand for `x : QuiverH.Obj G`. Likewise `map0 : G → H` maps the underlying vertex types. In `map1` the local name `map0` makes the two endpoints of the result depend on the preceding field.

Compare the two calls. `QuiverH.Build_QuiverH A H` takes two stored fields. `QuiverMorphism.Build_QuiverMorphism G H u v` takes two parameters followed by two stored fields. The binders `{x y : G}` belong to `map1`. They add no arguments to the constructor.

```rocq
Check QuiverH.Build_QuiverH.
Check QuiverMorphism.Build_QuiverMorphism.
About QuiverMorphism.map1.
```

### Explicit and implicit arguments

The projection `QuiverMorphism.map1` has implicit arguments on both sides of the structure argument. To apply it to a single arrow, let Rocq infer the endpoints from the arrow. To pass the operation on to another constructor, leave the endpoints available as binders.

```rocq
Section Calls.
  Context {G H : QuiverH} (m : QuiverMorphism G H)
          {x y : G} (f : QuiverH.Hom G x y).

  Check QuiverMorphism.map1 m f.
  Check @QuiverMorphism.map1 G H m.
  Example named_endpoints :
    QuiverMorphism.map1 m (x:=x) (y:=y) f =
    @QuiverMorphism.map1 G H m x y f := refl _.
End Calls.
```

Read `Arguments QuiverMorphism.map1 {G H} m {x y} _` in three groups. Rocq infers `G H` from `m`, takes `m` explicitly, then infers `x y` from the final argument. To pass the field on with both binders still available, write `@QuiverMorphism.map1 G H m`.

### When inference needs help

Given `u : B → G`, the library operation `induce_quiver G u` forms a quiver with vertices `B` and arrow types `QuiverH.Hom G (u x) (u y)`. A map from this quiver to `G` can use `u` on vertices and pass each arrow through unchanged.

Here `u` supplies the first field. Its domain `B` alone cannot identify which structure with underlying type `B` to use. The second field depends on that choice.

```rocq
Fail Definition ambiguous {B : Type} (G : QuiverH) (u : B → G) :
    QuiverMorphism (induce_quiver G u) G :=
  QuiverMorphism.literal {| map0 := u; map1 := λ _ _ f ↦ f |}.

Definition induced {B : Type} (G : QuiverH) (u : B → G) :
    QuiverMorphism (induce_quiver G u) G :=
  @QuiverMorphism.literal (induce_quiver G u) G
    {| map0 := u; map1 := λ _ _ f ↦ f; |}.
```

The return type of `ambiguous` names the intended source, but Rocq starts the inferred record with fresh parameter holes. In the second definition, `@QuiverMorphism.literal` fixes the two parameters before Rocq checks `map1`. Parenthesize a compound parameter such as `(induce_quiver G u)`.

### Naming the structure argument and declaring coercions

Write `as msg` after the last field to choose the argument name displayed for the structure in its projections. A leading `>` asks Rocq to use the constructor as a coercion. This is useful for a single-field wrapper.

```rocq
Prod Inductive > Envelope := wrap payload : QuiverH as msg.
About Envelope.payload.
Definition enclose (G : QuiverH) : Envelope := G.
```

`About` shows `Arguments Envelope.payload msg`. In `enclose`, Rocq inserts `Envelope.wrap G`. To coerce in the other direction, place `:>` on a field. For example, a function-valued field lets you apply the structure directly.

```rocq
Prod Inductive Handler (A : Type) := call :> A → A.

Example call_handler (A : Type) (h : Handler A) (a : A) :
  h a = Handler.call h a := refl _.
```

Rocq checks each coercion. A field whose target is itself a registered structure has additional [inheritance rules](#inheriting-fields).

### Reconstructing a value from projections

A projection applied to a constructor reduces directly. Rebuilding a record from its projections is the converse, often called the η rule for records. For the ordinary projections used here, the proof can require a case split. For example, a variable `e` hides the constructor of `Envelope`.

```rocq
Fail Definition rebuild_by_reduction (e : Envelope) :
  Envelope.wrap (Envelope.payload e) = e := refl _.

Definition rebuild (e : Envelope) : Envelope.wrap (Envelope.payload e) = e.
Proof. destruct e. exact (refl _). Defined.
```


## Inheriting fields

Suppose we want a quiver with a distinguished vertex. We can store a quiver `G` and a point of `G`. We can also store the vertex type, the arrow family and the distinguished vertex side by side. The latter representation lets later fields refer directly to `Obj` and `Hom`. Writing it by hand requires us to repeat the quiver declaration and provide a way back to the original type.

### Flattening a parent with `:>`

Call the structure whose fields we reuse the **parent**. In the field form, a coercion field such as `graph :> QuiverH` asks the plugin to include the parent's stored fields at that position. This operation is called **flattening**.

```rocq
Prod Inductive PointedQuiver :=
  graph :> QuiverH;
  point : Obj.

Print Structure PointedQuiver.
Check PointedQuiver.Build_PointedQuiver.
Print PointedQuiver.graph.
```

The constructor `PointedQuiver.Build_PointedQuiver A H x` takes exactly three arguments. To see where the quiver comes from, compare the following ordinary Rocq declarations.

```rocq
Module Flat.
  Inductive PointedQuiver := {
    Obj :> Type;
    Hom : EndoRelation Obj;
    point : Obj
  }.

  Definition graph (p : PointedQuiver) : QuiverH :=
    QuiverH.Build_QuiverH (Obj p) (Hom p).
  #[reversible] Coercion graph : PointedQuiver >-> QuiverH.
End Flat.
```

The single `Prod Inductive` command supplies all three declarations automatically, together with their argument conventions, exports and field predicates. The transparent function `PointedQuiver.graph` builds a quiver from the two inherited projections. Rocq inserts the function when a quiver is expected. Reversibility is a setting for type inference. It supplies no inverse function. Inspect the registration with `Print Coercion Paths PointedQuiver QuiverH.` The field attribute `#[reversible=no]` requests a forward-only coercion.

Here is the abridged output of `Print Structure PointedQuiver.` Each `Field` has a record projection. The separate `Parent` line records how to recover the quiver.

```text
Fields ( Obj; Hom; point )
Field Obj from QuiverH.Obj (coercion)
Field Hom from QuiverH.Hom
Field point
Parent graph (coercion)
```

```rocq
Example flat_point (A : Type) (H : EndoRelation A) (a : A) :
  PointedQuiver.graph (PointedQuiver.Build_PointedQuiver A H a) =
  QuiverH.Build_QuiverH A H := refl _.

Example inherited_field (p : PointedQuiver) :
  PointedQuiver.Hom p = QuiverH.Hom p := refl _.

Definition forget_point (p : PointedQuiver) : QuiverH := p.
Example inserted_graph (p : PointedQuiver) :
  forget_point p = PointedQuiver.graph p := refl _.
```

In `inherited_field` the right side elaborates to `QuiverH.Hom (PointedQuiver.graph p)`. Unfolding `graph` exposes a constructor, so its second projection computes even for a variable `p`. Use `PointedQuiver.graph p` to request the quiver explicitly. The syntax `p.(PointedQuiver.point)` works for a stored field. Rocq rejects `p.(PointedQuiver.graph)` because `graph` is an ordinary function.

A case split binds just the three stored fields. The constructor and the eliminator branch have no intervening `let` for the parent. When updating an older proof, remove the parent binder and any `subst` for it.

```rocq
Example rebuild_point (p : PointedQuiver) :
  PointedQuiver.Build_PointedQuiver (PointedQuiver.Obj p)
    (PointedQuiver.Hom p) (PointedQuiver.point p) = p.
Proof. destruct p as [A H x]. exact (refl _). Defined.
```

### Depending on the reconstructed parent

Sometimes the type of a later field needs the whole quiver. For example, let `P` assign a type to each quiver. We can ask for an element of the type assigned to `graph`.

```rocq
Prod Inductive WithData (P : QuiverH → Type) :=
  graph :> QuiverH;
  extra : P graph.

Definition read_extra (P : QuiverH → Type) (s : WithData P) : P s :=
  WithData.extra s.

Example extra_type (P : QuiverH → Type) (A : Type) (H : EndoRelation A) :
  WithData.pred P A H = P (QuiverH.Build_QuiverH A H) := refl _.
```

While checking `extra`, the plugin gives `graph` its reconstructed value. It substitutes that value into the field type before declaring the inductive. Thus the last argument of the constructor has type `P (QuiverH.Build_QuiverH Obj Hom)`. The occurrence of the quiver constructor expresses the dependency on the whole quiver. For a completed structure `s`, the same type can be written `P s` through the coercion.

In a literal for `PointedQuiver`, supply `Obj`, `Hom` and `point`. Both forms reject `graph`, even if its value is a quiver and all three fields are present.

```rocq
Section PointLabels.
  Context (A : Type) (H : EndoRelation A) (x : A) (Q : QuiverH).
  Definition by_label :=
    PointedQuiver.literal {| point := x; Obj := A; Hom := H |}.
  Fail Check PointedQuiver.literal {| graph := Q; Obj := A; Hom := H; point := x |}.
  Fail Check @PointedQuiver.literal {| Obj := A; Hom := H; graph := Q; point := x |}.
End PointLabels.
```

The diagnostic `Unexpected field PointedQuiver.graph. Stored fields: Obj, Hom, point.` gives the available labels. If you want the caller to supply a particular quiver, keep the parent bundled.

### When a parent stays bundled

Choose a bundled representation when the constructor should accept a particular `G` and the projection should return that very argument. An ordinary colon stores `G`. The attribute `#[unflatten]` keeps the same representation while also asking Rocq to insert the projection as a coercion.

```rocq
Prod Inductive StoredPoint :=
  graph : QuiverH;
  point : QuiverH.Obj graph.

Prod Inductive PointedQuiverUnflattened :=
  #[unflatten] graph :> QuiverH;
  point : graph.

Example bundled_point (G : QuiverH) (x : G) :
  PointedQuiverUnflattened.graph
    (PointedQuiverUnflattened.Build_PointedQuiverUnflattened G x) = G := refl _.
```

| Declaration | Stored fields | To use `p` as a `QuiverH` |
|---|---|---|
| `graph : QuiverH` | `graph point` | Write `StoredPoint.graph p`. |
| `graph :> QuiverH` | `Obj Hom point` | Rocq inserts the reconstructed parent. |
| `#[unflatten] graph :> QuiverH` | `graph point` | Rocq inserts the stored parent. |

For automatic flattening, use a `:>` field without its own binders. Its type must resolve directly to a registered record with projections. Supply every parameter that Rocq cannot infer. For example, `Notation Quiver := QuiverH.` lets `Quiver` resolve directly to the same record. A transparent definition that merely computes to a record type can fail this test. The plugin does no general reduction or instance search to discover a parent. Other `:>` fields, including a coercion to `Type`, follow ordinary Rocq rules. `#[unflatten]` requires an eligible parent.

### Parameterized parents

Return to the table of entries. A revision records the current entry and its previous value. Storing two entries would allow the keys to differ. By inheriting the current entry and declaring `previous : V key`, we express the common-key requirement directly in the type.

```rocq
Prod Inductive Revision (K : Type) (V : K → Type) :=
  current :> Entry K V;
  previous : V key.

Example previous_value (K : Type) (V : K → Type) (k : K) (v old : V k) :
  Revision.previous (Revision.Build_Revision K V k v old) = old := refl _.
```

The plugin substitutes `K` and `V` into the checked parent field types. The constructor takes `K V` once, followed by `key value previous`. When a parent has implicit parameters, use inference, a named argument such as `(A:=T)`, or a full application such as `@P T B`. For ordinary implicit parameters in square brackets, supply a later explicit argument to trigger insertion or name the implicit parameter yourself.

```rocq
Prod Inductive Batch {K : Type} (V : K → Type) := first : K; payload : V first.

Prod Inductive ByName (K : Type) (V : K → Type) :=
  batch :> Batch (K:=K) V;
  next : V first.

Prod Inductive ByPosition (K : Type) (V : K → Type) :=
  batch :> @Batch K V;
  next : V first.
```

### Local aliases and public names

Suppose a new interface uses `Vertex` for the type of vertices. We also want to write `edge` locally for readability, while keeping `Hom` for clients. An explicit list after the parent label expresses both choices. Write the new name on the left.

```rocq
Prod Inductive Marked :=
  graph ( edge := Hom; Vertex ::= Obj; ) :> QuiverH;
  point : Vertex;
  loop : edge point point.

Print Structure Marked.
Check Marked.Vertex_pred.
Check Marked.Hom.
Fail Check Marked.edge.
Fail Check Marked.Obj.
```

| List entry | Names available in later fields | Public projection and literal label |
|---|---|---|
| `Hom` | `Hom` | `Hom` |
| `edge := Hom` | `Hom` and `edge` | `Hom` |
| `edge ::= Hom` | `edge` | `edge` |

An inventory needs a semicolon to distinguish it from an ordinary field binder. Write `(x;)` for one entry. With several entries the final semicolon is optional. The parent determines the field order. Although the list mentions `Hom` first, `Marked` stores `Vertex Hom point loop`. The local alias `edge` disappears after the declaration. A public rename changes the projection, the literal label and the corresponding predicate name.

```rocq
Definition mark (A : Type) (H : EndoRelation A) (x : A) (f : H x x) : Marked :=
  Marked.literal {| Vertex := A; Hom := H; point := x; loop := f |}.

Fail Prod Inductive Missing := graph ( Obj; ) :> QuiverH.
Fail Prod Inductive Repeated := graph ( Obj; Hom; edge ::= Hom ) :> QuiverH.
```

List every stored field of the immediate parent exactly once or omit the entire list. For a further declaration inheriting from `Marked`, copy `Vertex Hom point loop` from `Print Structure Marked.` Leave out `graph` and `edge`. A list requests flattening, so it cannot be combined with `#[unflatten]`.

### Inheriting argument names and avoiding capture

Flattening reads the current `Arguments` declaration of each parent projection. A new child sees any renaming already in effect. Earlier children keep their own conventions.

```rocq
Prod Inductive Message := run {A : Type} (a : A) : A.
Arguments Message.run _ {T} _ : rename.

Prod Inductive Worker :=
  api ( use := run; ) :> Message;
  check : ∏ (X : Type) (a : X), use (T:=X) a = a.

About Worker.run.
Example named_index (w : Worker) (X : Type) (a : X) :
  Worker.run w (T:=X) a = @Worker.run w X a := refl _.
```

The local alias `use` supports named arguments and `@`. An inner binder can shadow it. The alias adds no projection, predicate or constructor argument. To check which implicit name survived a potential clash, inspect `About Worker.run.`

A parameter or earlier field can hide a short parent name. A new inherited name can also hide a reference in the parent's application. Use a qualified reference to identify the global declaration. Here `One` is the library's one-element type.

```rocq
Module Defaults.
  Definition Key := One.
End Defaults.

Module QualifiedNames.
  Import Defaults.
  Prod Inductive Field (K : Type) := kind : Type; index : K.
  Fail Prod Inductive Capture :=
    field ( Key ::= kind; index ) :> Field Key.
  Prod Inductive Safe :=
    field ( Key ::= kind; index ) :> Field Defaults.Key.
End QualifiedNames.
```

In the failed declaration, the unqualified `Key` originally denotes `Defaults.Key`. After the expansion it could refer to the new field `Key`. The plugin rejects that capture. The qualified application has the same meaning in both contexts.

### Choosing what two parents share

A change records an input and an output of the same type. If we store two independent packages, each would have its own type and we would need a separate equality to relate them. To use a single type for both values, give both parents explicit lists. Keep the same public name for the type and separate the values with `::=`.

```rocq
Prod Inductive Input := item : Type; data : item.
Prod Inductive Output := item : Type; data : item.

Fail Prod Inductive Clash := source :> Input; target :> Output.

Prod Inductive Change :=
  source ( item; before ::= data ) :> Input;
  target ( item; after ::= data ) :> Output.

Print Structure Change.
Example one_type (c : Change) : Input.item c = Output.item c := refl _.
Example second_value (A : Type) (x y : A) :
  Output.data (Change.Build_Change A x y) = y := refl _.
```

The query reports both origins as `Field item from source (Input.item) and target (Output.item)`. The first occurrence of `item` determines its position. The second reuses it. The result has three constructor arguments, `item before after`. If both lists also keep `data`, there are only two arguments.

```rocq
Prod Inductive Unchanged :=
  source ( item; data ) :> Input;
  target ( item; data ) :> Output.

Example same_value (c : Unchanged) : Input.data c = Output.data c := refl _.
```

Sharing identifies constructor arguments. Both occurrences must come from distinct explicit lists. You can use three or more lists or repeat a parent under another label. An ordinary field or a parent without a list cannot participate. A local alias `:=` preserves the public name, so it cannot separate two arguments.

The field types must be convertible after substitution of the earlier fields. A coercion or a one-way universe inclusion is insufficient. Implicit arguments must agree in position, name and insertion mode. If any contributing projection is a coercion, the shared projection is a coercion too.

For example, renaming the two types separately while leaving `data` shared would give `data` two independent types. Rocq rejects that choice.

```rocq
Fail Prod Inductive ConflictingTypes :=
  source ( item; data ) :> Input;
  target ( other ::= item; data ) :> Output.
```

### Inheriting through several levels

A further declaration inherits the stored fields of its immediate parent. To recover a parent from an earlier level, compose the generated functions.

```rocq
Prod Inductive LabelledPoint (L : Type) :=
  pointed :> PointedQuiver;
  label : L.

Check LabelledPoint.Hom.
Fail Check LabelledPoint.graph.
Definition original_graph {L : Type} (p : LabelledPoint L) : QuiverH :=
  PointedQuiver.graph (LabelledPoint.pointed p).
Print Coercion Paths LabelledPoint QuiverH.
```

`LabelledPoint` stores `Obj Hom point label`. `Print Structure LabelledPoint.` traces `Hom` through `PointedQuiver.Hom` to `QuiverH.Hom`.

## When a fixed-parent structure is generated

Sometimes the choice of parent should appear in the type of a value. Suppose a function accepts two loops in the same quiver. If each argument contains its own quiver, the signature alone cannot express that the two quivers agree. With a common parameter `G` we can give both arguments the type `QuiverWithLoopStructure G`.

For an eligible declaration `S` the plugin generates a second structure `SStructure`. The two types offer different interfaces to the same list of fields.

### A loop at a chosen vertex

A loop consists of a vertex `base` and an arrow from it to itself. The flat declaration also stores the quiver fields that give these expressions their types.

```rocq
Prod Inductive QuiverWithLoop := pack
  quiver ( Obj; Hom ) :> QuiverH;
  base : Obj;
  arrow : Hom base base.

Print Structure QuiverWithLoop.
Print Structure QuiverWithLoopStructure.
Check QuiverWithLoop.pack.
Check QuiverWithLoopStructure.pack.
```

| Type | Constructor call | Stored labels |
|---|---|---|
| `QuiverWithLoop` | `QuiverWithLoop.pack A H x f` | `Obj Hom base arrow` |
| `QuiverWithLoopStructure G` | `QuiverWithLoopStructure.pack G x f` | `base arrow` |

In the second type, `G` is a parameter. Its projections supply the types needed to check `base` and `arrow`. Inherited names and local aliases are resolved through that parameter. Only the remaining fields get projections and predicates. The explicit constructor name `pack` is reused in each module. With a default constructor, the second one would be `QuiverWithLoopStructure.Build_QuiverWithLoopStructure`.

### A loop in a fixed quiver

If we wrote the second type ourselves, its fields would look like this.

```rocq
Module Fixed.
  Inductive Loop (G : QuiverH) := pack {
    base : QuiverH.Obj G;
    arrow : QuiverH.Hom G base base
  }.
End Fixed.
```

For the generated type, a module alias shortens qualified names and a notation shortens the type. They refer to the same generated declarations even though the module name and the type name belong to different namespaces.

```rocq
Module LoopIn := QuiverWithLoopStructure.
Notation LoopIn := QuiverWithLoopStructure.

Definition as_loop (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) : LoopIn G :=
  @LoopIn.literal G {| base := x; arrow := f |}.

Print Structure LoopIn.
Check LoopIn.base_pred.
Check LoopIn.pred.
```

To switch between the two forms, pass the reconstructed parent to the literal, or pass the parent's fields to the flat constructor.

```rocq
Definition underlying_loop (l : QuiverWithLoop) : LoopIn (QuiverWithLoop.quiver l) :=
  @LoopIn.literal (QuiverWithLoop.quiver l)
    {| base := QuiverWithLoop.base l; arrow := QuiverWithLoop.arrow l |}.

Definition with_loop (G : QuiverH) (l : LoopIn G) : QuiverWithLoop :=
  QuiverWithLoop.pack (QuiverH.Obj G) (QuiverH.Hom G)
    (LoopIn.base l) (LoopIn.arrow l).

Example repacked_arrow (l : QuiverWithLoop) :
  QuiverWithLoop.arrow (with_loop l (underlying_loop l)) =
  QuiverWithLoop.arrow l := refl _.
```

The functions `underlying_loop` and `with_loop` are ordinary client definitions. The plugin supplies the two structures and their constructors. You choose when to convert between them.

### Generation rules

- Use one named, flattened parent and at least one additional stored field. With zero or multiple flattened parents, or with a wrapper containing only its parent, the command generates just the flat type.
- Existing parameters keep their order and binding conventions. The parent becomes the next explicit parameter. The remaining fields keep their original order.
- Put the parent first when possible. A later parent must be independent of earlier fields and movable without capturing names. The check is conservative. An earlier field with a `where` clause, an earlier field name appearing in the parent type, or the parent label occurring in an earlier field type can prevent generation.
- If you have opened `Module S.` yourself, the second type is generated inside it, with full type path `S.SStructure.SStructure` after closing the module. An open section suppresses generation. If `SStructure` conflicts with a parameter, field, alias, constructor or visible global name, the command warns and keeps the flat declaration. Generation stops after one level.

A parent may occur in the middle of a declaration. In `Tagged`, the type `Input` is independent of `tag`, so the second constructor takes `L`, the input, then the tag. In `Dependent`, the parent needs the earlier fields `K` and `V`, so only the flat type is available.

```rocq
Prod Inductive Tagged (L : Type) :=
  tag : L;
  input :> Input.
Check TaggedStructure.Build_TaggedStructure.

Prod Inductive Dependent :=
  K : Type;
  V : K → Type;
  entry :> Entry K V.
Fail Check DependentStructure.
```

### Supplying inherited fields in a literal

The imported type `Category` extends `QuiverH` with an identity arrow at each vertex, a composition operation and three laws. Its generated function `Category.quiver` is a coercion. We can therefore use `C : Category` wherever a quiver is expected. The field `Category.identity C x` supplies a loop at `x`.

Compare two ways to use these inputs. In the flat form you name every stored field, including the inherited ones. In the fixed form you pass `C` once and name only the added fields.

```rocq
Definition quiver_with_identity_loop (C : Category) (x : C) : QuiverWithLoop :=
  QuiverWithLoop.literal
    {| Obj := Category.Obj C;
       Hom := Category.Hom C;
       base := x;
       arrow := Category.identity C x |}.

Definition identity_loop_in (C : Category) (x : C) : LoopIn C :=
  @LoopIn.literal C {| base := x; arrow := Category.identity C x |}.
```

The two `arrow` projections reduce to the same supplied field.

```rocq
Example read_identity_loop (C : Category) (x : C) :
  (QuiverWithLoop.arrow (quiver_with_identity_loop C x) = Category.identity C x) :=
    refl _.

Example same_identity_arrow (C : Category) (x : C) :
  LoopIn.arrow (identity_loop_in C x) = QuiverWithLoop.arrow (quiver_with_identity_loop C x) := refl _.
```

## Field notation

### Which operation does a law use?

A previous field is already in scope as a local name. A projection such as `QuiverMorphism.map1` needs a structure argument. Within a declaration you can use either form, because flattening also puts the reconstructed parent in scope.

```rocq
Prod Inductive CheckedMap (G H : QuiverH) :=
  original :> QuiverMorphism G H;
  witness : ∏ {x y : G} (f : QuiverH.Hom G x y),
    map1 f = QuiverMorphism.map1 original f.
```

Here `map1 f` calls the local field. `QuiverMorphism.map1 original f` selects the same operation through `original`. Writing `map1 original f` would put a structure in the argument position for `f`.

### Giving a field a notation with `where`

A notation for a projection usually expects a structure argument. While we are declaring the structure there is no such argument to pass. A field-level `where` lets us write the same notation using the local operation.

Attach `where` to the field that introduces the operation. In this example `x ⋆ y` expands to `combine x y` in the declaration of `stable`. The import already reserves the infix syntax `⋆`. The new scope gives that syntax a meaning for this field.

```rocq
Declare Scope stable_scope.
Delimit Scope stable_scope with stable.

Prod Inductive Stable (A : Type) :=
  combine : A → A → A
    where "x ⋆ y" := (combine x y) : stable_scope;
  stable : ∏ x : A, (x ⋆ x)%stable = x.
```

On an inherited field, all the public names and local aliases from that parent are available. In `Category`, `compose g f` means the composite obtained by applying `f` first and then `g`. Here `apply_pair` is a local name for that operation. The list also names the three laws of `Category` so that every stored field is accounted for.

```rocq
Declare Scope loop_scope.
Delimit Scope loop_scope with loop.

Prod Inductive WithComposition :=
  category ( Obj; Hom; identity; apply_pair := compose;
              left_unit; right_unit; assoc ) :> Category
    where "g ∘ f" := (apply_pair g f) : loop_scope;
  point : Obj;
  step : Hom point point;
  witness : (step ∘ step)%loop = Category.compose category step step.
```

The `where` clause is active in later fields and expires at the end of the declaration. The scope delimiter `%loop` selects a scope. It cannot restore an interpretation that has expired. To give clients the same syntax, declare its meaning separately using the public projection.

```rocq
Fail Definition expired (C : Category) {x y z : C}
    (g : Category.Hom C y z) (f : Category.Hom C x y) :
    Category.Hom C x z := (g ∘ f)%loop.

Notation "g ∘ f" := (Category.compose _ g f) : loop_scope.
```

Use `and` to attach several interpretations to one field. Each notation needs an existing parsing rule. HoTTM reserves `∘`. Here the two `Local Notation` declarations introduce the dotted spellings. A quoted token such as `"Hom.compose"` follows its notation rule even if a local field is called `compose`. An ordinary identifier abbreviation can be shadowed by a field binder.

```rocq
Module FieldLaws.
  Local Notation "Hom.compose" := Category.compose : category_scope.
  Local Notation "Hom.identity" := Category.identity : category_scope.
  Local Open Scope loop_scope.

  Prod Inductive Dotted :=
    category :> Category
      where "Hom.compose" := compose : loop_scope
        and "Hom.identity" := identity : loop_scope;
    point : Obj;
    witness : (Hom.compose (Hom.identity point) (Hom.identity point))%loop =
              identity point.
End FieldLaws.
```

When two scopes use the same token, inspect `Locate "∘".` or give an explicit scope delimiter. A notation that expands to a projection with holes can already occupy some of its argument positions. Use the qualified projection with `@` to supply those arguments yourself.

## Generated predicates

### Names and argument order

To construct a value by stages, we often need a type for the remaining work. That type can contain operations, data or proofs. A **field predicate** in this language is a type family. Its result need not be a proposition. A predicate can be applied before we have a structure value. A projection requires the completed structure.

`Prod Inductive` defines one type family for each stored field. It names the last one `S.pred` and every earlier one `S.f_pred`. Use `Print Structure S.` to find the names and `Print` to see what each family computes.

```rocq
Print Entry.key_pred.
Print Entry.pred.
Fail Check Entry.value_pred.

Example after_key (K : Type) (V : K → Type) (k : K) :
  Entry.key_pred K V k = V k := refl _.
Example value_type (K : Type) (V : K → Type) (k : K) :
  Entry.pred K V k = V k := refl _.
```

Both results are `V k` for different reasons. In `key_pred`, `k` is a proposed key and the value is still missing. In `pred`, `k` is the dependency needed to state the type of the value.

### What remains to be supplied?

To predict the arguments and result for a field `f`, use the stored fields from `Print Structure`.

1. Find the earlier fields mentioned in the checked type of `f`. Include their dependencies recursively, including implicit arguments and occurrences under binders. Expand reconstructed parents and local aliases.
2. Set aside those dependencies and `f`. If nothing remains, pass just the dependencies. The result is the declared type of `f`.
3. Otherwise pass the dependencies and a candidate for `f`. The result describes every remaining field in declaration order, including any independent earlier fields. One field gives its type directly. Several give a right-nested `Sig`.
4. Prepend only the structure parameters needed by the resulting family, including those needed to type other parameters. They keep their binding conventions. Dependencies and candidates are explicit.

Here `∑ x : A, B x` denotes the dependent pair type `Sig A (λ x ↦ B x)`. A term of this type supplies an `x` and a term of `B x`. A sequence of such pairs keeps later components in the scope of earlier ones.

Consider the three stored fields of `Revision K V`, in order `key value previous`. Both values depend on `key`. Neither depends on the other.

```rocq
Section RevisionFields.
  Context (K : Type) (V : K → Type) (k : K) (v old : V k).

  Example after_revision_key :
    Revision.key_pred K V k = (∑ _ : V k, V k) := refl _.
  Example after_value :
    Revision.value_pred K V k v = V k := refl _.
  Example after_previous :
    Revision.pred K V k old = V k := refl _.
End RevisionFields.
```

The last predicate takes `old` even though the result is independent of `old`. Supplying `previous` still leaves the earlier field `value`. The predicate for the inherited `value` now has the name `Revision.value_pred` because a new field follows it. The reconstructed `current` has no predicate of its own.

### Parameters that disappear

The set of parameters can vary from one generated family to another. In the simplest case a field does not mention one of the parameters of the structure.

```rocq
Prod Inductive Only (A B : Type) := chosen : A.
Check Only.Build_Only.
About Only.pred.
Example single_field (A : Type) : Only.pred A = A := refl _.
```

`Only.Build_Only` takes `A` and `B`. The predicate only needs `A` to describe `chosen`.

### Requesting a uniform family for every field

To request a field type or a completion regardless of position, use `Derive Admissibilities` or `Derive Completions`. The type `One` has a single constructor `One.pt`. In a completion it records that no further choice is required. All four commands below put their results in the module where you run them. Use a separate module to avoid colliding with existing definitions.

| Command | Names for field `f` | Result |
|---|---|---|
| `Derive Admissibilities S.` | `f_admissible` | The declared type on its dependencies. |
| `Derive Completions S.` | `f_completion` | Always takes a candidate. Returns the missing fields, or `One@{Set}` when complete. |
| `Derive Predicates S.` | `f_pred`, including the last field | Uses the conditional rule above. |
| `Derive Structure Predicates S.` | `f_pred`, with `pred` for the last field | Uses the same rule and registers an [existing record](#registering-an-existing-record) for structure syntax. |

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

The first three commands generate families only. The families are transparent definitions, so their results can be checked by conversion. For `Prod Inductive` they retain the needed parameter conventions. For an ordinary inductive they make their arguments explicit, including generalized section variables. `Derive Structure Predicates` retains the parameter conventions for its own families. Repeating a derivation in another module leaves the original structure registration in effect.

## Recursive fields

### From leaves to trees

An entry stores a key and a value whose type depends on that key. A tree node has the same pattern. It stores a type `A` of branch positions and a function assigning a subtree to each position. The subtree at each position can have its own branching type.

```rocq
Prod Inductive Tree := node
  A : Type;
  children : A → Tree.

Definition leaf : Tree@{Set} :=
  Tree.node Zero (Zero_rect (λ _ ↦ Tree)).
Definition parent : Tree@{Set} :=
  Tree.literal {| A := One; children := λ _ ↦ leaf |}.

Example only_child : Tree.children parent One.pt = leaf := refl _.
```

The same constructor builds both trees. At a leaf there are no positions, so empty elimination gives the required function out of `Zero`. At the parent there is one position, and following it leads to the leaf. The instance `Tree@{Set}` allows branching types in `Set`. The tree itself lives one universe higher because a node stores such a type.

What remains to build a node once we choose its branching type? Exactly one function. What type must that function have? The same calculation we used for [entries](#names-and-argument-order) answers both questions.

```rocq
Derive Admissibilities Tree.
Derive Completions Tree.

Example after_positions (X : Type) : Tree.A_pred X = (X → Tree) := refl _.
Example child_family (X : Type) : Tree.pred X = (X → Tree) := refl _.
Example child_type (X : Type) : children_admissible X = (X → Tree) := refl _.
Example complete_node (X : Type) (k : X → Tree) :
  children_completion X k = One@{Set} := refl _.
```

The generator examines the finite list of fields of the current constructor. The type of `children` mentions the earlier field `A`. Supplying `X` and `k` accounts for both fields. Each `k i` is already a tree, so the calculation ends here. Proving a property of every subtree calls for induction.

### Induction over the children

For a motive `P : Tree → Type`, the branch of `Tree.Tree_rect` receives the stored fields `X` and `k`, followed by an induction hypothesis for each position. Its type is visible in the argument `step` below.

```rocq
Definition tree_induction (P : Tree → Type)
    (step : ∏ (X : Type) (k : X → Tree),
              (∏ i : X, P (k i)) → P (Tree.node X k)) :
    ∏ t : Tree, P t :=
  Tree.Tree_rect P step.

Definition copy_tree : Tree → Tree :=
  Tree.Tree_rect (λ _ ↦ Tree) (λ X _ ih ↦ Tree.node X ih).

Example copy_node (X : Type) (k : X → Tree) :
  copy_tree (Tree.node X k) = Tree.node X (λ i ↦ copy_tree (k i)) := refl _.
```

For `copy_tree`, the hypothesis `ih i` is the copy of the child at `i`. At a leaf its domain is empty. At the parent the one recursive call copies the leaf. This extra argument belongs to the induction principle. The constructor and literal still take just the two fields, and `Print Structure Tree.` lists just `A` and `children`.

### Nested children and inherited fields

We can instead store a whole list of children. In this case the recursive occurrence is **nested** under `List.List`.

```rocq
Prod Inductive Rose := rose forest : List.List Rose.
Definition tip := Rose.rose List.nil.
Definition fork := Rose.literal {| forest := List.cons tip List.nil |}.
Definition branches : Rose → List.List Rose :=
  Rose.Rose_rect (λ _ ↦ List.List Rose) (λ xs ↦ xs).
Example read_forest : branches fork = List.cons tip List.nil := refl _.
```

Here the ordinary branch receives the list alone. An induction hypothesis for each element of the list would require a separate induction principle or a guarded recursive proof. The same distinction applies to an optional child, even when we inherit the field.

```rocq
Prod Inductive Slot (X : Type) := slot : option X.
Prod Inductive Wrapped := base :> Slot Wrapped; tag : One.
Definition bottom := Wrapped.literal {| slot := None; tag := One.pt |}.
Definition above := Wrapped.literal {| slot := Some bottom; tag := One.pt |}.
Example inherited_child : Slot.slot above = Some bottom := refl _.
Example missing_child (t : One) : Wrapped.pred t = option Wrapped := refl _.
```

Substitution gives `slot : option Wrapped`. The other stored field is `tag`. The transparent coercion `Wrapped.base` reconstructs the parent from the slot. It contributes no binder to the constructor or its induction branch and cannot appear as a literal label. If a parent parameter occurs in none of its stored field types, a reference to the child through that parameter can disappear from the flattened constructor altogether.

### When every node needs a child

What if the constructor requires a child unconditionally? Rocq accepts the following strictly positive declaration. Induction explains why it has no inhabitants.

```rocq
Prod Inductive Chain := | link (tail : Chain).
Example tail_type : Chain.pred = Chain := refl _.
Definition empty_chain : Chain → Zero :=
  Chain.Chain_rect (λ _ ↦ Zero) (λ _ ih ↦ ih).
Example remove_link (t : Chain) :
  empty_chain (Chain.link t) = empty_chain t := refl _.
```

With the constant motive `Zero`, the induction hypothesis for the tail already gives an element of `Zero`. Returning it proves the step. Thus any proposed chain would give an element of the empty type. A tree can terminate by choosing an empty branching type. A link offers no such choice.

<a id="choosing-an-owner"></a>

## Alternatives and indexed families

A walk on two vertices starts at either vertex. Each extension adds one step. We can record its length in its type, so a walk of length zero cannot be obtained by extending a shorter walk.

```rocq
Module WalksByLength.
  Prod Inductive Walk : Nat → Type :=
    | start (vertex : Two) :> Walk Nat.zero
    | step length : Nat; prefix : Walk length; : Walk (Nat.succ length).
```

Each bar introduces a constructor. The first line uses a named binder. The second lists two fields separated by a semicolon. The last semicolon ends the field list before the result annotation. You can also write the second line as `| step (length : Nat) (prefix : Walk length) : Walk (Nat.succ length)`. Both forms give Rocq the same recursive argument. In a family with no indices, the result annotation can be omitted.

### Constructing a walk

The annotation `:>` on the result of `start` asks Rocq to insert this constructor when it expects a walk. The result index is still zero. The field names of a literal select arguments of a particular constructor. We can supply them in either order.

```rocq
  Definition here (v : Two) : Walk Nat.zero := v.
  Definition once (v : Two) : Walk (Nat.succ Nat.zero) :=
    Walk.step.literal {| prefix := here v; length := Nat.zero |}.
  Example inserted (v : Two) : here v = Walk.start v := refl _.
  Example positional (v : Two) :
    once v = Walk.step Nat.zero (Walk.start.literal {| vertex := v |}) := refl _.
  Fail Definition too_long (v : Two) : Walk (Nat.succ Nat.zero) := v.
```

### Completing a choice

Suppose we choose the length `n` of the prefix. We need a walk of length `n`. Once we have that walk, the constructor has all its arguments. The terminal predicate, the admissibility of the prefix and the two completions express these facts.

```rocq
  Example remaining n : Walk.step.length_pred n = Walk n := refl _.
  Example acceptable n : Walk.step.prefix_admissible n = Walk n := refl _.
  Example terminal n : Walk.step.pred n = Walk n := refl _.
  Example ready n (w : Walk n) :
    Walk.step.prefix_completion n w = One@{Set} := refl _.
```

Now prescribe the **result** length `i`. Even after choosing the prefix, we must give a path from `Nat.succ n` to `i`. The type `at_index i` collects the choices in order, ending with that path. The function `pack` transports the constructed value along it.

```rocq
  Example compatibility i n (w : Walk n) :
    Walk.step.prefix_completion_at i n w = (Nat.succ n = i) := refl _.
  Example choices i :
    Walk.step.at_index i = (∑ (n : Nat) (_ : Walk n), Nat.succ n = i) := refl _.
  Definition extend i n (w : Walk n) (p : Nat.succ n = i) : Walk i :=
    Walk.step.pack i (n,(w,p)).
  Example compute n (w : Walk n) :
    extend (Nat.succ n) n w (refl _) = Walk.step n w := refl _.
```

For a family `F : ∏ i : I, J i → Type`, supply a pair `(i,j)` in `Sig I J` as the target. A constructor returning `F x y` requires a path `(x,y) = (i,j)` in that total space. The second coordinate is compared after transport. The same rule works when two indices repeat an argument or an index is a computed expression. It retains the path even when both endpoints agree. In a universe, transporting along different loops can give different results.

### Reading fields and proving a law

A walk constructed by `start` has no prefix. To work with a known step, give the projection an element of `Walk.step.Data`. This record stores precisely the arguments of `step`. Use a native record literal or `Walk.step.build` for the data and `Walk.step.inject` to form the walk.

```rocq
  Definition fields n (w : Walk n) : Walk.step.Data :=
    {| Walk.step.length := n; Walk.step.prefix := w |}.
  Example read n (w : Walk n) : Walk.step.prefix (fields n w) = w := refl _.
  Example inject n (w : Walk n) :
    Walk.step.inject (fields n w) = Walk.step n w := refl _.
  Fail Check Walk.step.prefix (here Two.zero).
```

To read the starting vertex of **any** walk, give a method for each constructor. The induction hypothesis tells us the starting vertex of the prefix. The proof that extending a walk preserves this vertex computes even when the prefix is a variable.

```rocq
  Definition origin : ∏ i, Walk i → Two :=
    Walk.Walk_rect (λ _ _ ↦ Two) (λ v ↦ v) (λ _ _ ih ↦ ih).
  Example origin_extend n (w : Walk n) :
    origin _ (extend _ n w (refl _)) = origin n w := refl _.
  Example back_home v : origin _ (once v) = v := refl _.
End WalksByLength.
```

### Choosing a constructor

The two constructors below use the same field names. Their laws differ, so a single predicate for the type would lose information.

```rocq
Module Tickets.
  Prod Inductive Ticket :=
    | any slot : Two; law : slot = slot
    | zero slot : Two; law : slot = Two.zero
    | none.
  Definition accepted : Ticket.any.pred Two.one := refl _.
  Definition refused (p : Ticket.zero.pred Two.one) : Zero := two_one_ne_zero p.
  Definition absent : Ticket := Ticket.none.literal.
  Print Structure Ticket.zero.
  Fail Derive Predicates Ticket.
  Module Selected.
    Derive Predicates Ticket.zero.
    Derive Completions Ticket.zero.
    Derive Admissibilities Ticket.zero.
    Example law_type x : law_pred x = Ticket.zero.pred x := refl _.
  End Selected.
End Tickets.
```

The three ordinary derivations accept a constructor of an ordinary Rocq inductive as well. They place names in the calling module and keep the suffix on the final field. A type name is sufficient only when there is exactly one constructor. `Derive Structure Predicates` takes a type name. A nullary constructor has no field families to derive. Its branch has a unique data constructor, a value named `literal`, and, for an indexed family, the index condition and its transport.

### Parameters and result indices

A key determines the type of a payload and the index of its table entry. The key need not be recoverable from the index. Write the parameters before the literal and the constructor arguments inside it, including any implicit key that inference cannot determine.

```rocq
Module Tables.
  Prod Inductive Table {K I : Type} (f : K → I) (V : K → Type) : I → Type :=
    | entry {key : K} (value : V key) : Table f V (f key).
  Definition store {K I} (f : K → I) (V : K → Type) (k : K) (v : V k) :=
    @Table.entry.literal K I f V {| value := v; key := k |}.
  Example payload {K I} (f : K → I) (V : K → Type) (i : I) (k : K) :
    Table.entry.key_completion_at f V i k = (∑ _ : V k, f k = i) := refl _.
End Tables.
```

Ordinary completions omit unused parameters. The prescribed-index operations keep the family parameters, then the target, then any fixed field arguments. They require the equality and transport operations from `HoTTM.Foundation.Equality`.

### Coercions and inheritance in an alternative

```rocq
Module Displays.
  Prod Inductive Point := carrier : Type; value : carrier.
  Prod Inductive Display :=
    | shown parent :> Point; loop : value = value
    | hidden.
  Example underlying (d : Display.shown.Data) :
    Point.value d = Display.shown.value d := refl _.
  Fail Check (Display.hidden : Point).
  Definition fixed (p : Point) : Display.shown.DataStructure.DataStructure p :=
    @Display.shown.DataStructure.literal p {| loop := refl _ |}.
End Displays.
```

A field marked `:>` belongs to the branch record. In this example Rocq inserts `Display.shown.parent` on that record. Flattening, explicit inventories, local aliases, public renaming, stored parents and fixed-parent generation follow the record rules. The local companion is called `DataStructure`. To recover a parent from an arbitrary sum, give an eliminator method for every branch. Bare joint fields support field binders. Put a notation for the family after its alternatives. A field-local `where` is available on the single record form.

A constructor marked `:>` on its **result** must have a source class that determines its preceding parameters. Rocq checks that the resulting coercion is uniform. A competing path that Rocq reports as ambiguous rejects the declaration, including a diamond through intermediate classes. Omit the conflicting marker and use the qualified constructor or projection explicitly. The command never inserts a path to change the result index of a coercion.

## Modules and sections

The declarations so far have used qualified names such as `Entry.key`. Sometimes you want short names in a proof, or you want to put your own operations next to the generated projections. These require different choices. Importing a module makes existing names available. Declaring the structure inside a module you opened lets you add new names there.

### Automatic modules and selective imports

At file level, `Prod Inductive S` creates and closes `Module S`. It exports the short type name and the coercions. The constructor, eliminators, projections and predicates are still qualified. Use `Import S.` for all the short names or `Import S (S(..)).` to bring just the type, constructor and eliminators into scope. If two structures export the same field name, use the qualified projection to make your choice independent of import order.

```rocq
Module Walks.
  Prod Inductive Mark (G : QuiverH) := point : G.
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

Inside a differently named module or functor, the generated module is nested. After `End Walks.` the full type path is `Walks.Mark.Mark`. The selective export lets `Import Walks.` expose `Mark` as a type. The shorter path `Walks.Mark` by itself names a module.

### Adding definitions in the same module

Open a module with the same name before declaring the type. The command uses that module and leaves it open. Add definitions, close the module yourself and choose what to export.

```rocq
Module Buffer.
  Prod Inductive Buffer (A : Type) :=
    initial : A;
    current : A.

  Definition reset {A : Type} (b : Buffer A) : Buffer A :=
    Buffer.literal {| initial := initial b; current := initial b |}.
End Buffer.
Export Buffer (Buffer).

Check Buffer.reset.
```

To keep the module open, the innermost module must match the type name. A file or section with the same name is insufficient. For a module with coercions, add `Export (coercions) S.` to expose them to importing files.

### Generalizing section variables

Rocq cannot open a new module inside a section. Put parameters on a standalone declaration or open the matching module before the section.

```rocq
Module ArrowAt.
  Section Graph.
    Context {G : QuiverH} (unused : G).
    Section Endpoint.
      Context (x : G).
      Fail Prod Inductive Endpoint := endo : QuiverH.Hom G x x.
      Prod Inductive ArrowAt := pack endo : QuiverH.Hom G x x.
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

Inside `Endpoint` the literal takes just `endo`. Its local qualifier is the section name. After `End Endpoint.`, `@pack` takes `x` and the field. After `End Graph.` the constructor takes `{G} x endo`, the projection takes `{G x} a` and the predicate takes `{G} x`. Rocq drops `unused`. The plugin reapplies the argument conventions after generalization. Native eliminators follow Rocq’s argument conventions.

A section variable can occur only in the type of a reconstructed parent. Suppose `Parent A` stores the same data for every `A`. The child still needs `A` after discharge so that its type determines which parent to return. In this case the printed sort can contain an application such as `(λ _ : Type ↦ Type) A`. It reduces to `Type` and keeps `A` visible to Rocq at `End`. The retained parameter adds no parent binder to the constructor branch. [Section examples](../Tests/StructureNamespaces/FlatParents.v)

### Registering an existing record

Use `Derive Structure Predicates` inside a module containing an ordinary brace `Inductive` to add the generated predicates, literal syntax, `Print Structure` and eligibility for inheritance. You choose the projection arguments and exports.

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

Example registered_levels@{o h +} (G : QuiverH@{o h}) (x : G) (f : QuiverH.Hom G x x) :
  @ManualLoop.literal@{o h} G {| arrow := f; base := x |} =
  @ManualLoop.Build_ManualLoop@{o h} G x f := refl _.

Example manual_loop (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  ManualLoop.arrow (@ManualLoop.literal G {| base := x; arrow := f |}) = f := refl _.
```

Before the `Arguments` commands, `About arrow.` shows an explicit first argument `G`. The commands make `G` implicit on both projections. Registration uses the existing constructor and fields as declared, so a record-valued coercion stays bundled.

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

To see the effect of registration on a later declaration, inherit from `ManualLoop`. An ordinary `Inductive` originally supplied the projections. Registration makes them available for flattening.

```rocq
Prod Inductive NamedLoop (G : QuiverH) (L : Type) :=
  loop :> ManualLoop G;
  label : L.
Print Structure NamedLoop.
```

The stored fields are `base arrow label`. A file that imports the compiled declarations can also query the structure, build a literal or inherit these fields without rerunning the derivation.

## A worked example with operations and laws

Consider two related tasks. We may want a type of monoids, so that we can write a function of an arbitrary monoid. Or we may have already chosen a binary operation and want to state exactly what would make it a monoid. A single declaration can serve both purposes.

### Extending a binary operation

Start with just the type and the operation. Use `:>` on the carrier to allow `x : B` when `B : Binary`.

```rocq
Prod Inductive Binary :=
  carrier :> Type;
  operation : carrier → carrier → carrier.
```

Now extend the structure. In a monoid, call the operation `mul` and write it as `⋆` in the laws. Putting the unit before the laws makes it available in the two unit laws. Associativity uses only the operation.

```rocq
Declare Scope product_example_scope.
Delimit Scope product_example_scope with prodex.

Prod Inductive Monoid :=
  binary ( carrier; mul ::= operation ) :> Binary
    where "x ⋆ y" := (mul x y) : product_example_scope;
  unit : carrier;
  assoc : ∏ x y z : carrier, ((x ⋆ y) ⋆ z)%prodex = (x ⋆ (y ⋆ z))%prodex;
  left_unit : ∏ x : carrier, (unit ⋆ x)%prodex = x;
  right_unit : ∏ x : carrier, (x ⋆ unit)%prodex = x.

Print Structure Monoid.
Print Structure MonoidStructure.
```

The full constructor takes `carrier mul unit assoc left_unit right_unit`. The transparent function `Monoid.binary` reconstructs the first two fields as a `Binary`. The second constructor takes a `Binary` followed by `unit assoc left_unit right_unit`. In those four fields each use of `mul` now refers to the operation of the supplied parameter.

All three laws are stored fields. Keeping them in the same declaration as the operations is a design choice. In HoTTM a flat declaration of the data and their laws is customary. The plugin treats proofs and other values uniformly. For example, if two parents share a law under the same public label, the constructor stores a single witness. If you need to retain two witnesses, give the fields distinct public names.

### Building a structure on a given operation

Take the endomaps of a type `A`, with composition as multiplication. Giving composition first lets us inspect the remaining requirements independently of the choice of unit.

```rocq
Definition endomaps (A : Type) : Binary :=
  Binary.literal
    {| carrier := A → A;
       operation f g := λ x ↦ f (g x) |}.

Definition endomap_structure (A : Type) : MonoidStructure (endomaps A) :=
  @MonoidStructure.literal (endomaps A)
    {| unit := λ x ↦ x;
       assoc f g h := refl _;
       left_unit f := refl _;
       right_unit f := refl _ |}.
```

The field `assoc` asks for an equality of functions. Both sides reduce to `λ x ↦ f (g (h x))`, so reflexivity suffices. The two unit laws use Rocq's conversion for functions. In a different example the same fields might require substantial proofs. `Prod Inductive` computes the types of the obligations and leaves their proofs to the author.

### Passing between the two interfaces

One generic definition suffices to put the parent and the remaining fields together. It is helpful to see every constructor argument in this definition.

```rocq
Definition assemble_monoid (B : Binary) (s : MonoidStructure B) : Monoid :=
  Monoid.Build_Monoid (Binary.carrier B) (Binary.operation B)
    (MonoidStructure.unit s) (MonoidStructure.assoc s)
    (MonoidStructure.left_unit s) (MonoidStructure.right_unit s).

Example recovered_operation (B : Binary) (s : MonoidStructure B) :
  Monoid.mul (assemble_monoid B s) = Binary.operation B := refl _.

Example recovered_law (B : Binary) (s : MonoidStructure B) :
  Monoid.assoc (assemble_monoid B s) = MonoidStructure.assoc s := refl _.
```

Both examples compute with variables for `B` and `s`. In particular, `recovered_law` retrieves the supplied proof itself.

### Asking for the missing fields

The predicates offer a third way to state a problem. Suppose we have chosen a type `A`, an operation `m` and a candidate unit `e`. We can ask for the laws as a single type, without naming an intermediate record.

```rocq
Example laws_for_unit (A : Type) (m : A → A → A) (e : A) :
  MonoidStructure.unit_pred (Binary.Build_Binary A m) e =
    (∑ (_ : ∏ x y z : A, m (m x y) z = m x (m y z))
       (_ : ∏ x : A, m e x = x),
       ∏ x : A, m x e = x) := refl _.
```

Why use `MonoidStructure.unit_pred` here? In the flat declaration, `unit : carrier` depends only on the carrier. The fact that `mul` precedes it does not make `mul` a dependency. Thus `Monoid.unit_pred A e` still asks for an operation as well as the three laws.

```rocq
Example choose_operation (A : Type) (e : A) :
  Monoid.unit_pred A e =
    (∑ m : A → A → A, MonoidStructure.unit_pred (Binary.Build_Binary A m) e)
  := refl _.
```

Making the parent a parameter changes which choices have already been made. The same dependency rule now gives a type for each of the two problems.

## Language reference

The command reuses Rocq’s inductive and record grammars. The additional syntax selects fields to inherit, defines local aliases and public names, and constructs registered records by label. The following **schematic grammar** gives the principal forms. Quoted tokens are literal. `?` marks an optional item and `*` permits zero or more repetitions. The ordinary Rocq grammar supplies binders, universe declarations, attributes, terms and notation clauses.

```text
declaration  ::= attributes? "Prod" "Inductive" ">"? name universes?
                 parameters sort? ":=" body notations? "."
body         ::= constructor? fields ("as" identifier)?
               | "|" alternative ("|" alternative)*
alternative  ::= constructor named-binders result?
               | constructor fields (";" result)?
result       ::= (":" | ":>") constructor-type
fields       ::= field (";" field)*
field        ::= attributes? identifier binders (":" | ":>") type notations?
               | identifier inventory ":>" parent-application notations?
inventory    ::= "(" selection ";" (selection (";" selection)* ";"?)? ")"
selection    ::= old | local ":=" old | public "::=" old
literal      ::= path ".literal" instance? assignments
               | "@" path ".literal" instance? argument* assignments
instance     ::= "@{" level* "}"
assignments  ::= "{|" assignment (";" assignment)* ";"? "|}"
assignment   ::= identifier binders ":=" term
```

Here `path` names a structure or a constructor branch, possibly through a module alias. The optional `instance` follows Rocq’s constructor reference syntax. Both `parameters` and `binders` may be empty. `sort` includes the colon. Only the constructor form accepts a parameter separator `|`. An inventory requires the parent syntax shown above. The plugin recognizes `::=` in that inventory without reserving a new operator throughout the term language. The [syntax table](#syntax-at-a-glance) gives examples with concrete punctuation.

### Generated interface

For a standalone field declaration `S`, let `p` stand for the structure parameters and `f₁ … fₙ` for the stored fields after expansion, sharing and public renaming. This is the interface before any subsequent `Arguments` commands.

| Name or expression | Convention |
|---|---|
| `S.S`, exported as `S` | The type applied to `p` with the declared binding modes. |
| `S.Build_S` or `S.c` | The parameters with their declared modes, then `f₁ … fₙ` in order. Only stored fields occur in the constructor telescope. |
| `S.f` | All parameters maximally implicit, then an explicit structure value, then the field's own arguments. |
| `S.parent` | A transparent coercion rebuilding the parent, with maximally implicit parameters and an explicit structure value. |
| `S.f_pred` and `S.pred` | One transparent family per stored field. The terminal name `pred` replaces the final `f_pred`. |
| `S.literal` and `@S.literal` | Both forms accept an optional constructor instance and each stored field at most once, in any order. |
| `S.S_rect` and related eliminators | The branch binds the stored fields and any [induction hypotheses](#induction-over-the-children) supplied by Rocq. A reconstructed parent adds no binder. |
| `SStructure` | Generated under the [single-parent conditions](#generation-rules). It has its own constructor, projections, literals and predicates. |

For each alternative `c`, use `S.c.Data`, `S.c.build`, `S.c.inject`, `S.c.literal`, `S.c.f`, `S.c.f_pred` (terminal `S.c.pred`), `S.c.f_admissible` and `S.c.f_completion`. Indexed branches also have `S.c.at_index`, `S.c.f_completion_at` and `S.c.pack`. Only stored fields have field-specific names. `Print Prod Constructors.` lists the available constructor literals. `Print Structure S.c.` inspects one alternative. The standalone form exports the short type and coercions. A matching open module leaves exports to the author.

### Universe parameters

Put attributes and universe modifiers before `Prod` and universe binders after the name. With no explicit modifier, the current Rocq universe settings apply. The generated families retain the source universe context and its constraints. Packaging multiple remaining fields in `Sig` can require additional levels.

```rocq
Polymorphic Prod Inductive Ranked@{i j | i < j} {X : Type@{i}} {Y : Type@{j}} :=
  | ranked (low : X) (high : Y).

Set Printing Universes.
About Ranked.
About Ranked.low_pred.
About Ranked.pred.
Unset Printing Universes.

Fail Check Ranked.low_pred@{Set Set}.
Section RankedLevels.
  Universes i j. Constraint i < j.
  Context (X : Type@{i}) (Y : Type@{j}) (x : X) (y : Y).
  Example ranked_levels :
    @Ranked.ranked.literal@{i j} X Y {| high := y; low := x |} = @Ranked.ranked@{i j} X Y x y := refl _.
  Fail Check Ranked.ranked.literal@{j i} {| low := x; high := y |}.
End RankedLevels.
```

With `i < j`, `Ranked.low_pred@{i j}` retains both levels, including the constraint. The explicit instance `@{Set Set}` fails because both levels would be equal. The branch literal passes its instance to `Ranked.ranked`. Reversing the levels violates the same constraint. With a monomorphic declaration the generated families have no universe instance to supply.

```rocq
Monomorphic Prod Inductive Flag := flag : One.
Fail Check Flag.pred@{Set}.
```

Rocq's record attributes also work in their usual positions. This declaration requests primitive projections.

```rocq
#[projections(primitive)] Prod Inductive Cell (A : Type) := contents : A.
Example read_cell (A : Type) (a : A) :
  Cell.contents (Cell.Build_Cell A a) = a := refl _.
```

### Declaration limits

Use a single inductive declaration with unrestricted elimination. Name each stored field distinctly within its constructor. Structure parameters may occur in the field types. A field can depend on any number of earlier fields. Recursive occurrences must satisfy Rocq’s strict positivity check, including after parent expansion.

```rocq
Prod Inductive Choice := | left_case (l : One) | right_case (r : One).
Fail Prod Inductive Negative := test : Negative → One.
Fail Prod Inductive Computed := input : One; copy := input.
Fail Prod Inductive Collision := item : One; item_pred : One.
Fail Check Collision.item.
```

| Restriction | Reason or alternative |
|---|---|
| Mutual blocks and coinduction | Use a separate declaration for each inductive when possible. |
| Anonymous or duplicate fields | Use distinct names within one branch. Other branches may repeat them. |
| Generated names | Reserve `Data`, `build`, `inject`, `pred`, field family names and, for indexed constructors, `at_index` and `pack` in each constructor module. |
| Branch modules in a section | Bind parameters on the declaration outside the section. A single unindexed binder declaration inside an existing owner keeps its original predicates. Ordinary constructor selection supports section discharge. |
| Let-bound parameters or fields defined with `:=` | Put a computed value in a separate definition. The plugin handles its own reconstructed parents and local aliases. |
| Restricted elimination or template polymorphism | Use a declaration with unrestricted elimination and ordinary universe polymorphism or monomorphism. |
| Field sorts | The declared field type must have sort `Prop`, `Set` or `Type`. The plugin rejects `SProp` and unresolved sort variables. |
| Name conflicts | Reserve the constructor, projections, `pred` and all generated `f_pred` names. Parent labels, aliases, parameters and direct fields must also be distinct. |

In `Negative` the new type occurs in the domain of a stored function, so Rocq rejects it. In `Tree` the new type is the codomain. Rocq also checks universe levels and the guardedness of recursive definitions.

In `Collision` the requested projection `item_pred` would have the same name as the predicate for `item`. A failed command rolls back its generated declarations, so you can correct the source and reuse the name.

When the result of a generated family has sort `Prop`, the plugin declares the result in `Set` by cumulativity. The body still computes to the original proposition.

```rocq
Prod Inductive Evidence (P : Prop) := witness : P.
Check (Evidence.pred : Prop → Set).
```

### Syntax at a glance

These forms are schematic. Substitute names and parameters from your declaration.

| Task | Syntax |
|---|---|
| Use the default constructor | `Prod Inductive S := x : A; y : B x.` |
| Name the constructor and projection argument | `Prod Inductive S (A : Type) := pack x : A as s.` |
| Declare constructor arguments | `Prod Inductive S (A : Type) := \| pack (x : A) (y : A).` |
| Choose between alternatives | `Prod Inductive S := \| c x : A; y : B x \| d.` |
| Prescribe a result | `Prod Inductive F : I → Type := \| c (x : A) : F (f x).` |
| Complete at an index | `F.c.pack i (x,p)` where `p : f x = i`. |
| Request a constructor coercion | `Prod Inductive > S := wrap x : P.` |
| Store a field with its own binders | `act {A : Type} (x : A) : A` |
| Inherit a parameterized parent | `p :> P a` or `p :> @P T a` |
| Keep the parent bundled | `p : P` or `#[unflatten] p :> P` |
| Keep, alias and rename inherited fields | `p (x; local_y := y; public_z ::= z) :> P` |
| Share a field | Give it the same public name in separate explicit lists. |
| Define notation for later fields | `where "g ∘ f" := (compose g f) : loop_scope` |
| Construct by position | `S.pack A a` or `S.Build_S a b` |
| Construct by label | `S.literal {\| x := a \|}` or `@S.literal A {\| x := a \|}` |
| Read a stored field | `S.x s` or `s.(S.x)` |
| Recover a flattened parent | `S.parent s` or a coercion inserted for `s` |
| Inspect a structure | `Print Structure S.` or `Print Structure Outer.S.S.` |
| Inspect a projection or predicate | `About S.x.`, `Check @S.x.`, `Print S.x_pred.`, `Print S.pred.` |
| Choose constructor universes | `S.literal@{i j} {\| x := a \|}` or `@S.literal@{i j} A {\| x := a \|}` |
| Fix a parent | `SStructure p` and `@SStructure.literal p {\| x := a \|}` |
| Add operations in the same module | `Module S.` … `Prod Inductive S … .` … `End S.` |
| Export the short type and coercions | `Export S (S).` and `Export (coercions) S.` |
| Register an existing record | `Derive Structure Predicates S.` |

For the precise syntax and behavior, see the [declaration command](../Infra/plugin/prod_inductive_namespace.mlg), [list grammar](../Infra/plugin/inherited_fields.ml), [inheritance rules](../Infra/plugin/structure_inheritance.ml), [literals](../Infra/plugin/structure_literal.ml), [predicate generation](../Infra/plugin/derive_inductive_predicates.ml), [derivation commands](../Infra/plugin/predicate_command.mlg) and [structure query](../Infra/plugin/structure_query.ml).

### Troubleshooting

Start with the earliest failing command. Use `Locate S.` to check the type name, `Print Structure S.` for the public fields and their origins, and `About S.f.` for the current argument positions. The structure query accepts a qualified type path or an abbreviation resolving to a registered record with projections. It reports current types, argument declarations and coercions alongside the stored origins and predicate names.

| Diagnostic or symptom | What to check |
|---|---|
| `Prod Inductive cannot open a module inside a section` | Open the matching module before the section or move the parameters onto the declaration. |
| `S.f` is missing after `End Outer.` | Use `Outer.S.f`, or `Import Outer.` and then `S.f`. The full type name is `Outer.S.S`. |
| `S.literal` fails to parse or resolve | Use a nonempty block beginning with an unqualified public projection. Check the module path and registration. |
| `expects … structure parameters before the fields` | With `@` supply all parameters in order. Use `_` for an inferred argument. |
| `Unexpected field` or `Repeated field` | Copy labels from `Fields`. Omit aliases and reconstructed parents. Check that a public rename uses the new label. |
| Rocq reports that `S.parent` is not a projection | Replace `s.(S.parent)` with `S.parent s`. Use a [bundled field](#when-a-parent-stays-bundled) to store the parent itself. |
| `Missing inherited fields`, `Unknown inherited field` or `Repeated inherited field` | List every stored field of the immediate parent once, using its public name on the right. |
| `requires a registered, fully applied structure coercion` | Use a binder-free `:>` field with a recognized parent. Check omitted parameters and local names hiding the parent. |
| `shadows the parent application` | Qualify the global name in the parent arguments or change the introduced label. |
| `Cannot share` or `Check dependencies of shared fields` | Check both origins, prior renames, dependent types and implicit argument conventions. Use `::=` to keep independent fields. |
| A projection expects a structure where you supplied a field argument | Use the local field directly or supply the reconstructed parent to the qualified projection. |
| `S.f_pred` is missing | If `f` is last, use `S.pred`. If it is a defined parent or local alias, check the underlying stored fields. |
| A constructor predicate is missing | Select the constructor, for example `Ticket.zero.pred`. Use `Print Prod Constructors.` to see the fields. |
| A constructor coercion is ambiguous or nonuniform | Use `:` on the result and apply the qualified constructor explicitly. A projection coercion takes the branch record as its source. |
| `SStructure` is missing | Check the number of flattened parents, dependencies before the parent, section state and [generation rules](#generation-rules). |

A parsing error can occur before `Fail` takes effect. To investigate a malformed literal or list, isolate it in a scratch buffer.
