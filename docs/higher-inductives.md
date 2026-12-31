# Higher inductives, truncations, and quotients

For the graph command and the foundation, use the following import.

```coq
From HoTTM Require Import Foundation.
```

For faces, iterated attachments, recursive loops and indexed transport, use `From HoTTM.Mathematics Require Import HigherCells.` instead. It exports the foundation. The foundation supplies quiver elimination, the HIT declaration and preview commands, standard presentations, truncations and quotients. Write `Circle.base` and `Circle.loop` for the circle constructors. [Foundational order](../Foundation/Dependencies.md) · [Worked examples](../Tests/Integration/HigherInductives.v)

A quiver, its realization and the mapping property of that realization play different mathematical roles. [Mathematical terminology](HoTTM-manual.md#quivers-and-realizations)

## Quivers and their realizations

A quiver `D : QuiverM` consists of a type of objects `QuiverM.Obj D`, a type of generating arrows `QuiverM.Mor D`, and two maps `@QuiverM.dom D` and `@QuiverM.cod D` from arrows to objects. Build the quadruple with `QuiverM.make Obj Arrow dom cod`. An arrow has a specified direction and there may be several arrows with the same endpoints. HoTTM allows both types to carry higher paths. Mac Lane calls these data objects and arrows in II.7. Adámek, Herrlich and Strecker use vertices and directed edges for the same incidence data in exercise 3A. Leinster also uses source and target for the boundaries of globular cells in §1.4. [Mac Lane, II.7](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Textbooks/Mac_Lane1998CategoriesForTheWorkingMathematician.2ndEdition.pdf#page=61) · [Adámek–Herrlich–Strecker, exercise 3A](https://tac.mta.ca/tac/reprints/articles/17/tr17.pdf#page=40) · [Leinster, §1.4](https://arxiv.org/pdf/math/0305049#page=50)

```coq
From HoTTM Require Import Foundation.

Section Realization.
  Context (D : QuiverM).
  Local Notation G := (FreeEqualityGroupoid D).
  Example realizes (a : QuiverM.Mor D) : QuiverM.dom a = QuiverM.cod a :> G :=
    FreeEqualityGroupoid.mor a.
End Realization.
```

`FreeEqualityGroupoid D` freely realizes the quiver relative to the existing paths in its object and arrow types. `D` itself can stand for `QuiverM.Obj D`, and `QuiverM.dom a` and `QuiverM.cod a` infer `D` from the arrow. The point constructor `FreeEqualityGroupoid.obj` coerces a vertex into the realization. The generating arrow `a` gives an equality `FreeEqualityGroupoid.mor a` between its realized endpoints. Identity, composition and inversion are operations on paths in the homotopy type `G`. Maps out of the realization specify images for the objects and a path between the prescribed images for each generating arrow. This interpretation uses the groupoidal nature of paths. Lurie discusses the relationship between homotopy types and ∞-groupoids in §1.2.5. [Lurie, §1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=53) · [Primitive realization](../Foundation/FreeEqualityGroupoid.v)

The parsing-only notation `FrEqGrpd` accepts the same universe instances as `FreeEqualityGroupoid`. The module alias `FrEqGrpd` gives the short names `FrEqGrpd.obj` and `FrEqGrpd.mor`. The two spellings agree by reflexivity even for a variable quiver. [Checked examples](../Tests/HIT/InputQuiver.v)

For `R : Relation A B`, an element of `RelatedPair R` records two endpoints and a witness relating them. Its projections are `RelatedPair.dom`, `RelatedPair.cod` and `RelatedPair.witness`. For `R : EndoRelation A`, `EndoRelatedPair R` bundles a generating arrow. At fixed endpoints its witness type `EndoRelatedPair.pred R x y` computes to `R x y`. The constructor `w := EndoRelatedPair.make R x y r` records `r : R x y`. In `FreeEqualityGroupoidRel A R`, the path `FreeEqualityGroupoidRel.mor w` goes from `FreeEqualityGroupoidRel.obj x` to `FreeEqualityGroupoidRel.obj y`. The quiver’s `QuiverM.Obj` and `FreeEqualityGroupoid.obj` coercions are public. The relation presentation uses an object coercion inside its defining section. At an arbitrary external object type `A`, use `FreeEqualityGroupoidRel.obj (R:=R) x`. [Related pairs](../Foundation/Quiver.v) · [Realization](../Foundation/FreeEqualityGroupoid.v) · [Checked public examples](../Tests/HIT/Elimination.v)

| Inputs | Dependent elimination | Point and path rules | Nondependent recursion | Point and path rules |
| --- | --- | --- | --- | --- |
| `QuiverM` | `FreeEqualityGroupoid_rect` | `FreeEqualityGroupoid_compt0`, `FreeEqualityGroupoid_compt1` | `FreeEqualityGroupoid_rec` | `FreeEqualityGroupoid_comp0`, `FreeEqualityGroupoid_comp1` |
| Relation | `FreeEqualityGroupoidRel_rect` | `FreeEqualityGroupoidRel_compt0`, `FreeEqualityGroupoidRel_compt1` | `FreeEqualityGroupoidRel_rec` | `FreeEqualityGroupoidRel_comp0`, `FreeEqualityGroupoidRel_comp1` |

Each point rule reduces to reflexivity. For a variable generating arrow, the path rules identify `apd` or `ap` with the specified morphism method. Both recursors take a target in an arbitrary independent universe. A quiver parameter can be given as `(𝒢:=D)` when the remaining data only specify its object type.

In a proof about `FreeEqualityGroupoid` or another HIT, ordinary data such as a coproduct of edge labels can be inspected with `destruct`. Eliminate the HIT value itself exclusively through its specified interface. Rocq rejects a client's raw `match` or `destruct` on `FreeEqualityGroupoid`. Its eliminator retains the edge method even on a variable input. [Elimination tests](../Tests/HIT/Elimination.v) · [HIT protection tests](../Tests/HIT/Protection.v)

In HoTTM’s default Ltac2 proof mode, `elim g.` selects the dependent rule for the displayed quiver or relation carrier. Supply the point method first and its morphism compatibility proof second. An explicit `elim g using FreeEqualityGroupoidRel_rect.` works as well. Rocq 9.1.1’s native tactic checks private matching before looking up a default scheme, and unfolding the relation carrier yields the primitive. HoTTM selects the appropriate public rule before that reduction. Rocq’s default suffixes are `_sind`, `_ind`, `_rec` and `_rect` for native `SProp`, `Prop`, `Set` and `Type`, respectively. HoTTM’s dependent `_rect` accepts motives in `Type`. In the mathematical grammar `Set` and `Prop` are bundles and their carriers supply these motives. The grammar rejects `SProp`. In native tactic code with the point method already available, `elim g using (FreeEqualityGroupoidRel_rect P f).` leaves the morphism obligation. [Tactic implementation](../Infra/Tactics/elim.v) · [Rocq 9.1.1 default elimination](https://github.com/rocq-prover/rocq/blob/V9.1.1/tactics/tactics.ml) · [Private-type check](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/tacred.ml) · [Sort-specific lookup](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/indrec.ml)

A vernacular declaration generates its own object and arrow types, constructors and incidence maps. For example, the preview of `Interval` shows `hit__Obj`, `hit__Arrow`, `hit__dom` and `hit__cod` as fields of its quiver. Its public mathematical constructors are `i0`, `i1` and `seg`. [Generator example](../Tests/HIT/InputQuiver.v)

### The homotopy coequalizer

The homotopy coequalizer of `dom, cod : Arrow → Obj` is the realization viewed through its mapping property. A map from the realization to a type `X` amounts to a function `k : Obj → X` together with a chosen path `k (dom a) = k (cod a)` for each `a : Arrow`. In HoTTM’s parallel-map presentation, `Coequalizer Arrow Obj dom cod` has constructors `Coequalizer.incl` and `Coequalizer.cocone`. Its recursor extends this data, computes judgmentally on `Coequalizer.incl`, and satisfies the stated path rule on `Coequalizer.cocone`. This is a mathematical correspondence between presentations. The generated declaration uses its own types of object and arrow labels. [Declaration](../Foundation/BasicHigherInductiveTypes.v) · [Recursor computations](../Tests/HIT/Computations.v)

Kraus and von Raumer call the unrestricted construction a *homotopy coequalizer*. Their relation `R x y` can carry witnesses with distinct mathematical content and need satisfy no equivalence-relation laws. With one object and one generating loop the realization is the circle. The terms *quotient* and *typal quotient* in their discussion belong to the Lean HoTT library. HoTTM’s `SetQuotient R` explicitly applies set truncation to `FreeEqualityGroupoidRel A R`. [Kraus–von Raumer, §I.B (arXiv §1.2), Def. 1 and eqs. (1)–(4)](https://arxiv.org/pdf/1901.06022v2#page=2) · [Set quotient](../Foundation/Quotient.v)

### Canonical cocones

For a sequence, the objects and arrows of the generating quiver both form the sum of the stages. The arrow indexed by `(n,x)` has source `(n,x)` and target `(succ n,f n x)`. The inclusions are the legs of the canonical cocone. The equality `TypeSequence.cocone n x` supplies their compatibility with the transition at this point. Together the legs and the family of these equalities give the whole cocone. A dependent section supplies a lift over each such equality. Its value on an inclusion computes judgmentally, and `TypeSequence.rect_beta_cocone` computes its action on the equality propositionally. [Sequential rules](../Foundation/TypeSequence.v)

For a parallel pair, `Coequalizer.cocone` equates the composites of the two maps with `Coequalizer.incl`. For a span, `Pushout.cocone` expresses agreement of `Pushout.inl` and `Pushout.inr` on the common source. The mapping equivalences extend a cocone to a map and recover its compatibility by applying that map to the generating equality. In a set quotient, `Quotient.cocone` is the image of a relation witness under realization and set reflection. Its mapping property takes set-valued targets. [Coequalizers](../Mathematics/Coequalizers.v) · [Pushouts](../Mathematics/Pushouts.v) · [Set quotients](../Foundation/Quotient.v)

The primitive `FreeEqualityGroupoid.mor` realizes an arrow of any quiver. A circle loop is a chosen self-equality and a suspension meridian identifies its two poles. Inside pushout descent data, `overlap_equiv` identifies the two fibers by univalence and `section_agreement` relates their section values. These are distinct from the compatibility equality in the pushout itself. The span cocone and its universal property are described in the HoTT Book, §6.8. [HoTT Book](https://hott.github.io/book/hott-a4-15-ge428abf.pdf#page=197)

## Declaring a type

With `#[qualified] Inductive`, the carrier names the generated module. The carrier is exported and the constructors and rules are addressed through the module, for example `Coequalizer.incl`, `Coequalizer.cocone` and `Coequalizer.rec_beta_cocone`. The attribute also applies to `Inductive?` previews. [Standard declarations](../Foundation/BasicHigherInductiveTypes.v)

```coq
Inductive ParallelArcs (A : Type) :=
  | start : ParallelArcs A
  | finish : ParallelArcs A;
  arc : A → start = finish :> ParallelArcs A.
```

`Inductive?` accepts the same declaration and prints its normalized signature, quiver realization, constructors, three eliminators, computation rules, and the kernel's universe contexts. It restores the incoming environment. In the `ParallelArcs` example the carrier, constructors and rules are available both unqualified and in `ParallelArcs_HIT`.

The graph fragment consists of one carrier, a nonempty block of external-argument point constructors and one or more path constructors. Each endpoint is a saturated application of a declared point constructor to external terms. Named parameters and telescope binders may occur in subsequent types and arguments. The parser accepts names, qualified names, universes, named applications, dependent products, arrows, parentheses and native equality. External path expressions admit `p⁻¹%_eq`, `(p⁻¹ · q)%_eq` and `(p · q)⁻¹%_eq`. Scope annotations on these expressions also work in the preview. Declare parameters on the HIT at module or file scope. Write `p : H` or `| p : H` for a singleton. A sum begins with a bar and each alternative has its own bar. A semicolon ends the entire sum. Joint fields are separated by semicolons. The final period closes the declaration. Neither a trailing bar nor a trailing semicolon is allowed. Grouping in products, dependent binders and path expressions belongs to the term grammar.

```coq
Inductive? PreviewSusp (A : Type) :=
  | pole_n : PreviewSusp A
  | pole_s : PreviewSusp A;
  meridian : A → pole_n = pole_s.
```

For a higher constructor, the optional `:>` names the carrier explicitly. In this example `meridian : A → pole_n = pole_s :> PreviewSusp A.` gives the same normalized signature. An omitted annotation uses the enclosing carrier applied to its parameters in declaration order. An explicit annotation must match that application. Both commands generate the same rules and universes across the two spellings.

The OCaml grammar passes the signature to the [native graph translator](../Infra/plugin/hit_graph.ml). It checks binding, arities and the ambient carrier, generates the abstract algebra for Rocq elaboration, and computes the displayed algebra. [Declaration and preview](../Infra/plugin/hit_declare.ml) elaborate the same commands. A preview restores the initial state. For a point with telescope Γ, a method gives an element in the motive over that point for each γ in Γ. For a generating arrow from l to r, the method is a lift over the realized morphism with the chosen point methods as endpoints. Both `H_rect` and `H_ind` use `Sig.lift` for this data. A constant motive yields recursion. Rocq elaborates and checks the entire realizing declaration. The safety of the guarded eliminator is shared by all signatures. The translation follows the algebra, displayed-algebra and section interpretation for the supported fragment. [Kaposi and Kovács](https://arxiv.org/abs/1902.00297) · [Reference implementation](https://github.com/akaposi/hiit-signatures)

## Faces and named methods

Open [Walkthrough.v](../Tests/HIT/Walkthrough.v) in Proof General. Use `C-c C-n` to advance one sentence. The first import supplies the usual foundation and the optional face operations.

```rocq
From HoTTM.Mathematics Require Import HigherCells.

Inductive Family (A : Type) :=
  pts : A → Family A;
  u : ∏ a : A, pts a = pts a;
  v : ∏ a : A, pts a = pts a;
  tile : ∏ a : A, u a = v a.
```

Write points, edges and faces in that order. A constructor can bind a telescope of external data. Give all carrier parameters in a point result. Within an endpoint omit those parameters when applying earlier constructors. An edge joins two points, possibly at different arguments. A face compares parallel words built from earlier edges, reflexivity, inversion and concatenation. The checker substitutes the edge arguments and tests conversion of the arguments of matching point constructors under the local telescope. A path between distinct arguments does not make them convertible. The `Fail` example exhibits reversed endpoints. The following `Detour` compares a composite with a correctly reversed edge.

`Inductive?` checks the declaration, prints the generated commands and rolls back. A graph uses the existing graph translation, including for `#[qualified]` and explicit carrier annotations. A declaration with faces supplies `H_rec` and `H_rect` and their constructor rules. Use a named result family for a dependent definition. For example, in the walkthrough the methods are given in an order different from the constructor order.

```rocq
Higher Definition section : ∏ z : Family A, P z :=
  tile => w; v => r; pts => b; u => l.
```

Here `b a` is a point over `pts A a`. The lifts `l a` and `r a` lie over the two loops. The witness `w a` lies in `cell P (tile A a) (l a) (r a)`. The section computes on a point by reflexivity. Its generated `section_beta_tile a` proves

```rocq
adjusted section (tile A a) (section_beta_u a) (section_beta_v a) = w a
```

The two edge laws change the endpoints of the actual dependent action to the specified lifts. For an ordinary map `wind : Family A → Circle`, use `corrected` with the two ordinary edge laws. `wind_image_tile a` names this corrected action. Both forms return the supplied witness, even in a type with distinct higher equalities. Give each method once, as a name or an application in the signature grammar. Bind compound proofs separately. Named clauses require a flat declaration. A constructor inside a functor instance can be addressed through its generated module, for example `Copy.Plate_HIT.mark` in [Cells.v](../Tests/HIT/Cells.v).

The implementation realizes the point and edge graph, then attaches a cone for each labeled face. [Disc](../Mathematics/CellAttachment/Disc.v) proves the filling and reading laws. [Cone](../Mathematics/CellAttachment/Cone.v) converts the seams to triangles. [Boundary](../Mathematics/CellAttachment/Boundary.v) recovers the specified cell, and [Words](../Mathematics/CellAttachment/Words.v) compares composite and inverse actions with the public edge computations. These proofs use the graph principles. No individual example needs a realization.

Use inferred universe instances in ordinary mathematics. The generated section keeps the motive and comparison levels separate. The [fixed-carrier clients](../Tests/HIT/CellUniverses.v) instantiate `Family@{h h h}` once with `l < h < k`. They prove the point, both edge and face computations for dependent motives in `Type@{l}` and `Type@{k}` and for ordinary targets in both universes. The smaller ordinary target uses cumulativity. The dependent rule takes the lower instance directly.

In [Boundary.rows_beta](../Mathematics/CellAttachment/Boundary.v) the paths between method values compose in the motive universe. Identifying that universe with the level used for the entire row forced a lower bound on the motive. The source cut in [Disc.cut_map](../Mathematics/CellAttachment/Disc.v) stays at the carrier level. The target cut and the action of the map need an upper bound for the carrier and the target. Equating the two cuts' levels constrained the target to the carrier universe. These choices preserve the original carrier in all four tests. No resizing is used.

## Iterated attachments

In [the walkthrough](../Tests/HIT/Walkthrough.v), a loop has two specified self-identifications. A third cell compares those identifications.

```rocq
Inductive Seal :=
  mark : Seal;
  line : mark = mark;
  | near : line = line | far : line = line;
  filling : near = far.
Section SealMaps.
  Context (Y : Type) (y : Y) (p : y = y) (q r : p = p) (h : q = r).
  Higher Definition send : Seal → Y :=
    mark => y; line => p; near => q; far => r; filling => h.
  Definition recovered : send_image_filling = h := send_beta_filling.
End SealMaps.
```

For a dependent section, start with the family `P`. A line from `x` to `y` acts on chosen values `u` and `v` in the family `λ p : x = y ↦ Sig.lift P p u v`. Repeat this construction at the next boundary. For instance, over `a b : p = q` with chosen lifts `l` and `r`, the next family is `λ t : p = q ↦ cell P t l r`. A method on `s : a = b` is a lift in that family between the chosen methods on `a` and `b`. [Globular.v](../Tests/HIT/Globular.v) gives two independent methods on this boundary and a separate parameterized example where a fourth cell compares two third cells.

The computation is propositional above the points. Applying a section to a cell gives endpoints determined by that section. To read the method, first change those endpoints by the **particular** computations at the previous dimension. The generated `send_image_filling` does this before comparison with `h`. Replacing a lower comparison by an arbitrary equality with the same endpoints would change the question.

[Uniform](../Mathematics/CellAttachment/Uniform.v) defines a boundary by recursion on its depth. A pair of points has depth zero. Each further pair is taken in the previous equality type. [UniformAction.beta_cell](../Mathematics/CellAttachment/UniformAction.v) reads the chosen method on the cell attached to a boundary of **any** depth. [Batch.beta_cell](../Mathematics/CellAttachment/Batch.v) does this simultaneously for a family of labels. [Alignment](../Mathematics/CellAttachment/Alignment.v) compares the restriction of the new section with the previous section and transports that comparison to the next boundary. The ordinary rule uses the corresponding comparisons for constant families.

The [globular generator](../Infra/plugin/hit_globular.ml) takes named, saturated parallel sides. Write constructors in increasing dimension with external arguments. The substituted higher boundaries must agree syntactically. Each stage elaborates the lower signature, pulls its methods back along the inclusion and attaches all labels of the current dimension together. The checked named towers reach dimension four.

### Three-cells over words

The [word generator](../Infra/plugin/hit_word.ml) also accepts a pair of faces between parallel edge words as the boundary of a three-cell. Words can contain named edges, reflexivity, inversion and either bracketing of concatenation. For example, the author can write

```rocq
Inductive WordBoundary :=
  | x : WordBoundary | y : WordBoundary | z : WordBoundary;
  | p : x = y | q : y = z | r : x = z;
  | α : (p · q)%_eq = r | β : (p · q)%_eq = r;
  γ : α = β.
```

For lifts `l`, `m`, `n` of the three edges, put `D t := cell P t (Sig.lift_concat l m) n`. The author supplies `a : D α`, `b : D β` and `h : Sig.lift D γ a b`. The [checked client](../Tests/HIT/WordBoundary.v) has `see_beta_γ : see_image_γ = h`. A second client requires two different methods over the same pair of faces. Swapping them fails.

In the lower realization, the image of a word under the inclusion and the word of the images are related by the concatenation and inverse laws. [WordAlignment](../Mathematics/CellAttachment/WordAlignment.v) proves the corresponding equations for lifts. Its `reframe` moves the two ends of a face. Its `compare_action` proves that changing the endpoints of the observed face agrees with reindexing the lower action. Applying `top` to the action computed by relative attachment gives the displayed image of the three-cell. Its inverse selects the seam method, and the counit recovers the input witness. For an ordinary motive the analogous equivalences convert paths in the target to lifts over the word.

Changing the bracketing on only one of two parallel faces changes the boundary. The generator rejects that declaration. A face comparing the two bracketings can take `Eq.assoc` as its ordinary method. The client tests this comparison and the dependent rule. A tower of dimension four or greater still requires named edges throughout.

The comparison for an iterated attachment still uses common levels for its cone data and methods. The fixed-carrier checks above concern the two-dimensional rule. They give no general resizing or independent-level result for iterated attachments.

## Recursive inputs

A recursive loop can inspect both an input and the section value there.

```rocq
Inductive Wheel :=
  centre : Wheel;
  turn : Wheel → centre = centre.
Section WheelSections.
  Context (P : Wheel → Type) (b : P centre)
    (d : ∏ x, P x → Sig.lift P (turn x) b b).
  Higher Definition read : ∏ x : Wheel, P x :=
    centre => b; turn => d.
  Definition at_input x : apd read (turn x) = d x (read x) := read_beta_turn x.
End WheelSections.
```

The fibre can have distinct higher equalities. [Recursive.v](../Tests/HIT/Recursive.v) distinguishes two methods into a product of the two-point type and a universe, using the identity and the swap of the two points. One method switches its answer when its recursive input changes. The same file exercises a whole label type of loops `L → Wheel → centre = centre`. In a family indexed by `i`, the label type may be `L i` and the input lies in the same fibre, as in [Polynomial.v](../Tests/HIT/Polynomial.v).

Each approximation adds a bouquet indexed by the labels and the preceding approximation. [Coordinates](../Mathematics/CellAttachment/Coordinates.v) records a section together with its comparison at the centre and the induced petal comparisons. [Descent](../Mathematics/CellAttachment/Descent.v) constructs compatible sections and their computation proofs along the sequence. Its overlap proof uses the comparison constructed there. It requires neither a comparison with a previously chosen cocone nor any stage data from the caller.

Two further shapes use different mathematical arguments. A nullary point with a unary operation and a seam from each successor to its input admits [contraction](../Mathematics/CellAttachment/Tower.v). The successor computes by the inverse of the given seam method. Its seam computation changes that endpoint explicitly. A labeled point with a path between any two inputs admits [propositional truncation](../Mathematics/CellAttachment/Collapse.v). In this case the supplied path method itself implies propositional fibres. For point-only declarations, Rocq supplies polynomial induction, including branches returning a child at a varying index. A branch receives the child function followed by its pointwise induction hypothesis.

For `line : ∏ x : C, base = x`, the author supplies `d : ∏ x (v : P x), Sig.lift P (line x) u v`. For every `x`, this contracts the fiber at `transport P (line x) u`. The [contraction argument](../Mathematics/CellAttachment/Contraction.v) uses that consequence of the method to recover the specified lift. The carrier can be realized by the one-point type. This argument does not apply to a loop with fixed endpoints.

For `edge : C → C → z = z`, the method is `∏ x y, P x → P y → Sig.lift P (edge x y) u u`. The [joint descent](../Mathematics/CellAttachment/Joint.v) constructs each bouquet from the pairs at the preceding stage. [Diagonal](../Mathematics/CellAttachment/Diagonal.v) extends data at equal stages to a section over all pairs. At stages of unequal number it transports from the nearer side of the diagonal. Its square law recovers the prescribed joint comparison when both arguments advance. Restricting the resulting section back to the diagonal returns the original section pointwise. This lets the computation proof descend over the same pairs as the constructor.

The `Multiple` test obtains `apd joint (edge x y) = d x y (joint x) (joint y)`. The `Detect` client changes either input to the method while keeping the other fixed, and distinguishes the resulting lifts by univalence. This checks dependence of the method on both values. It makes no assertion that the computed section attains every possible value.

## Indexed transport and substitution

A result sort `I → Type` introduces one index. Within a constructor write every parameter, then the result index. Inside a boundary apply the point constructor just to its label.

```rocq
Inductive Corridor (I : Type) (s t : I) (r : s = t) : I → Type :=
  endpt : ∏ i : I, Corridor I s t r i;
  lane : ∏ e : One, Nat → transport (Corridor I s t r) r (endpt s) = endpt t;
  join : ∏ (e : One) (k : Nat), lane e k = lane e (Nat.succ k).
```

The ordinary result has type `∏ i : I, Corridor I s t r i → Y`. A dependent result has type `∏ (i : I) (x : Corridor I s t r i), P i x`. In [Indexed.v](../Tests/HIT/Indexed.v), the general vertex label is `v : V`, its position is `i v` and an incidence `a : E` specifies two vertices and an index path. The lane and face labels may depend on that incidence. For the declaration `Deck`, the family `Deck_HIT.edge_lift I V E i s t r P b a` first carries the source value over the index path, then asks for a lift over the chosen edge. A face clause gives a lift between the two lane methods in that family. The ordinary and dependent computations return the supplied face. Omit transport only when the endpoints already lie in the same fibre.

The [realization](../Mathematics/CellAttachment/Pane.v) retains a path from each vertex position to the requested index. [Indexed](../Mathematics/CellAttachment/Indexed.v) proves the changes of base and recovers edge and face actions using [Compare](../Mathematics/CellAttachment/Compare.v). In the substitution test, pulling back along `h` uses an explicit `ap h r = t` to compare a new path with the old one. Applying that change of base to a face gives the substituted face. The final example uses univalence to show why distinct transport labels on the same endpoints cannot be silently identified.

For two different labels `r s : i a = i b`, the author supplies `e : r = s`. Write `edge_over F x y` for the family sending `t` to `transport F t x = y`. If `first k` and `second k` lie over `r` and `s`, respectively, the new boundary has the form `transport (edge_over F (z a) (z b)) e (first k) = second k`. A face label may select different lane labels on its two sides. The two lane families must have a common label type and fixed vertices and base paths. The [checked example](../Tests/HIT/Routes.v) gives the full syntax and rejects a reversed base identification.

The [construction](../Mathematics/CellAttachment/Routes.v) represents the second lane over the first base path and transports it along `e`. Given the displayed family of edge methods `D`, the second endpoint of the face method lies over the second lane, and the first is `reindex D e (d k)`. Induction on `e` converts these methods before applying the panel eliminator, so the vertex still computes by reflexivity. The two edge computations and the action on the transported face recover the given data. Under substitution, endpoint identifications whisker the new paths. A comparison at the first label and the two base equalities determine the comparison at the second. The proofs `face` and `displayed` transport the boundary and its method together. The client checks their action on the supplied computation.

## Uniform formation for indexed recursive loops

The [mixed family](../Mathematics/CellAttachment/Mixed.v) takes an index type `I`, labels `L i` and a function `next : ∏ i, L i → I`. At each output index there is a point `b i`. For every label `l`, an input in fiber `next i l` generates a loop at `b i`. The displayed method sees that input and its section value in the changed fiber. There is no order or equality requirement on the two indices.

The [native compiler](../Infra/plugin/hit_indexed.ml) accepts any finite nonempty list of such loop constructors after the point family. Each takes the output index, an arbitrary telescope of external labels and one direct recursive argument. The argument must have the declared parameters and an index determined by the preceding external data. Both endpoints must be the point at the output index. The family and its constructors cannot occur in a label type or an index expression. The compiler uses ordinary induction on the disjoint sum of the label telescopes to calculate the child index and select the appropriate method. The original single fiberwise rule retains its earlier specialization.

The sequence starts with the empty family and advances all fibers simultaneously. Each bouquet is indexed by the sum over labels of the previous fiber at the corresponding child index. The recursive hypothesis on a seam comes from that same child fiber. The eliminator and its computation proof both descend along these seams. [Shift and Loom](../Tests/HIT/Mixed.v) exercise a change of index, reindexing along an arbitrary map, multiple constructors with different dependent telescopes, reordered clauses and missing or ill-typed inputs. Each generated point law is judgmental. Each loop law returns the chosen method applied to the section at its declared child.

This formation rule allows a direct recursive argument in each loop. The separate joint rule handles two inputs to a based loop. Neither provides arbitrary recursive boundaries, simultaneous recursive points and faces, or general semantics for all positive higher signatures.

In [the joint loop example](../Tests/HIT/Recursive.v), the method for
`edge x y` receives both recursive values. A polynomial constructor
`cons : A → Polynomial A a0 → Polynomial A a0` together with a path
`cons A a0 a0 (zero A a0) = zero A a0` needs a recursive point and a law
about that point. The [diagnostic test](../Tests/HIT/audit.py) checks
that this signature still reports unsupported recursion.

## Computation and assumptions

For a graph, `H_rect` eliminates into a dependent family of types. `H_ind` specializes to a Rocq proposition-valued motive. `H_rec` eliminates into an ordinary constant type with path-valued methods. Each has a theorem named `H_<rule>_beta_<constructor>`. For point constructors the proof is reflexivity. For higher constructors the dependent rule uses propositional computation of the quiver and the constant rule translates it through transport in a constant family. The standard interface includes interval, circle, suspension, relation-indexed quiver realization, homotopy coequalizer, and pushout.

The graph construction uses two primitive assumptions. `FreeEqualityGroupoid.mor` supplies the paths for the generating arrows. `FreeEqualityGroupoid_rect` computes judgmentally on `obj`. Its single propositional computation rule, `FreeEqualityGroupoid_compt1`, gives the dependent action of `rect` on `mor`. The realized type and its point constructor are a private-matching inductive and an ordinary constructor. The transparent eliminator matches to a function from its entire method for realized morphisms before applying that method outside the match. A neutral scrutinee retains the method. Fresh signatures specialize this primitive and add zero axioms. Tests compare neutral terms with distinct morphism methods, check judgmental point reduction, and exercise the prohibition on raw matching and scheme generation. The regressions and kernel audit support this implementation contract. A semantic consistency proof for Rocq's private-inductive encoding is a separate metatheoretic question. [Coq-HoTT PR 1758](https://github.com/HoTT/Coq-HoTT/pull/1758) · [Upstream regressions](https://github.com/HoTT/Coq-HoTT/blob/master/test/bugs/github1758.v) · [Rocq private matching](https://rocq-prover.org/doc/v9.1/refman/language/core/variants.html#private-matching-inductive-types)

The object and generating-arrow types occupy independent universes bounded by that of the realization. Packaging them in `QuiverM@{o a}` takes universe `max(o+1,a+1)`. `FreeEqualityGroupoid@{o a h}` takes this quiver as a parameter and can live at any `h` bounding `o` and `a`, including their maximum. The motive level `m` is independent of `h`. In `FreeEqualityGroupoid_rect@{o a h m u}`, the morphism method uses `Sig.lift@{h m m u}` with `h ≤ u` and `m ≤ u`. The generated label types live at the chosen carrier level. Mathematical constructions can instantiate the carrier at the actual input universe. For example, both truncations send `Type@{u}` to `Type@{u}`. Set truncation uses the large space of small proposition-valued predicates internally. Its two higher auxiliary levels support classification and univalence. It uses no resizing principle. [Universe regressions](../Tests/HIT/Universes.v)

## Path operations and transport

`Eq.concat` and `Eq.inv` use `eq_scope` with delimiter `eq`. A reflexive path at `x` is `refl x`. The square constructor has its own unit in `square_scope`. Write `p⁻¹%_eq`, `(p · q)%_eq`, `(p⁻¹ · q)%_eq`, `(p · q⁻¹)%_eq`, `(p · q · r)%_eq` and `(p · q)⁻¹%_eq`. Concatenation associates to the left and inversion binds more tightly than application. Each path operand receives the equality scope at its head. An intervening function interprets its own arguments in their usual scopes. `%eq` explicitly extends the scope throughout its expression. Rocq can print that spelling with further delimiters where another operation occurs. [Rocq notation scopes](https://rocq-prover.org/doc/v9.1/refman/user-extensions/syntax-extensions.html#notation-scopes) · [Checked examples](../Tests/Integration/FoundationalInterfaces.v)

For a family `P`, `Sig.lift P p u v` is the type of lifts of `p` from `u` to `v`. At a reflexive base it computes to the fiber equality `u = v`. A section `f` induces the lift `apd f p`. The pair constructor `Sig.eq_of_lift p d` turns a base path and its lift into equality in the total space. [Equality interface](../Foundation/DependentEquality.v)

For a dependent pair `w`, `Sig.base_change w p` reconstructs the pair over the endpoint of `p` with second component `transport P p w.2`. Its first projection is `p` by `Sig.ap_pr1_base_change`. At a reflexive base it gives Sigma η. In a constant family, `lower_beta f p` identifies `apd f p` with `(transportconst p (f x) · ap f p)%_eq`. Recursion uses this identity and left cancellation to compute on generating morphisms. At `p := refl x`, the composite `(transportconst p b · q)%_eq` reduces to `(refl b · q)%_eq`. For variable `q` its comparison with `q` is `Eq.unit q`. When `q` is reflexivity the comparison computes judgmentally. [HoTT Book, §2.3](https://homotopytypetheory.org/wp-content/uploads/2013/03/hott-online-611-ga1a258c.pdf#page=85) · [Equality interface](../Foundation/DependentEquality.v)

The equality module supplies `invconcat_to_concatinv`, `transport_compose`, and `eq_cod_based_rect` for induction with fixed final endpoint. In the equivalence module, `eq_translation` changes both endpoints by path induction. The cubical eliminators use `eq_translation_equiv` to transport within the carrier universe. The equations `eq_inversion`, `equiv_ap`, `prod_eq`, and `sigma_fiber_eq` identify types. Use `eq_inversion_equiv` or `equiv_ap_equiv` when a proof must compute with inversion or `ap`. The equality `funext f g : (f ∼ g) = (f = g)` is univalence applied to `funext_equiv f g`. Its forward map `funext_equiv f g h` constructs a function identity from a homotopy. Its inverse computes to `happly` on a variable path. The two inverse laws are `happly_funext` and `funext_happly`. Univalence supplies the propositional comparison `ua_counit (funext_equiv f g)` for the equivalence recovered from the equality. [Conversion tests](../Tests/Integration/FunctionExtensionality.v) For a product identity, apply the inverse of `sigma_eq_equiv` to a base path and a lift in the constant family. [Foundation](../Foundation/Equivalence.v) · [Checked examples](../Tests/Integration/IdentityAndTruncation.v)

## Truncations and ordinary mathematics

`PropTrunc A` is the sequential colimit of one-step quiver realizations that connect every pair of old points. Given a witness of A, every transition is homotopic to a constant map. The compatible contractions give a contraction of the colimit. Elimination into the proposition of contraction witnesses proves `prop_trunc_is_prop`. The section `PropTrunc_rect` computes at `ptr a` by reflexivity. [Van Doorn](https://arxiv.org/abs/1512.02274) · [Implementation](../Foundation/PropositionalTruncation.v)

For set truncation, send a to the predicate b ↦ ∥a = b∥. Each approximation freely connects points whose predicates mutually imply each other at every b. These generating arrows are small. The colimit classifies points by predicates. For a fixed a, the total space of points with the same code as a is contractible by induction on the total spaces over the stages. Transport and projection give a retraction from the code to paths out of a representative. Codes are propositions, so these path spaces are propositions. Induction extends sethood to all points. For elimination into a set family, a candidate value carries mere evidence that it comes from a representative. This candidate type is a proposition and its projection computes at `str a`. This is a locally small image construction using quiver quotients and sequential colimits. [Rijke's modified join construction](https://arxiv.org/abs/1701.07538) · [Small image](../Foundation/SmallImage.v) · [Set reflection](../Foundation/Truncation.v)

`SetQuotient R` is the set truncation of the quiver realization of any type-valued relation. Use `quot`, `Quotient.cocone`, `Quotient.rect`, and `Quotient.rec`. The universal property is `Quotient.maps_equiv`. Use `Quotient.rect2` for dependent binary operations, `quotient_map` for a relation-preserving map, and `quotient_eq_equiv` for the bundled effectiveness equivalence. For a proposition-valued equivalence relation, `quotient_effective` identifies paths of classes with relatedness in both directions. `quotient_descend2` takes separate congruence proofs for a binary map. `quotient_binary_operation` specializes this to a quotient-valued operation. [Quotient interface](../Foundation/Quotient.v)

`PropRelation A B` means A → B → HProp. `exists_merely` truncates a dependent sum, and `rel_comp R S a c` truncates the type of intermediate b with witnesses of R a b and S b c. The library provides introduction, elimination into any HProp, and both associativity implications. `image_pred` uses the existing homotopy fiber, `corestrict_surjective` proves surjectivity onto that image, and `quotient_surjective` proves mere existence of representatives. For a set-valued map and a relation describing its kernel, `quotient_factor_map` is the induced map into the target. It computes on representatives and `quotient_factor_embedding` proves that its fibers are propositions. The logical proposition wrapper and the reflexive, symmetric, transitive and equivalence structures are the existing HoTTM declarations. [Relations and images](../Foundation/RelationalComposition.v)

A contraction `C : ContractibleType` gives `equality_in_contractible_type x y : ContractibleType` and `contractible_type_prop C : HProp`. For `r : ∑ B : Type, SplitEpi C B`, the carrier of `@retract_contr C r` computes to `r.1`. The propositions `contractibility_prop A` and `propositionality_prop A` carry the defining predicates themselves. For `P Q : HProp`, `iff_hprop_eq P Q` identifies their carrier types given a pair of implications. Use `hprop_ext` for equality in the type of bundled propositions. Import `HoTTM.Foundation.Truncation` for the predicate `truncated`, its closure under equivalence and dependent products, and its applications to dependent lifts and squares. [Contractibility](../Foundation/PointwiseEquality.v) · [Logic](../Foundation/Logic.v) · [Truncation](../Foundation/Truncation.v)

## Cubical equalities

In `EqualitySquare p p' p0 p1`, the arguments are the top, left, right and bottom edges. The top and left edges share a source. The right and bottom edges share a target. `EqualitySquare.boundary s` gives `p · p0 = p' · p1`, and `EqualitySquare.of_boundary` is the equivalence from this equality to a square. Transposition reverses the boundary equality. In `EqualitySquare.naturality h p`, the components of the homotopy occupy the top and bottom edges, so the boundary is the inverse of `PointwiseEquality.naturality h p`. Horizontal and vertical pasting compose the corresponding outer edges. The center of each `EqualitySquare.fill_*` contraction supplies the missing edge together with its square. [Squares](../Foundation/EqualitySquare.v)

`DependentEqualitySquare B s` takes four lifts in the same order and computes to a square in the fiber over a reflexive base. `EqualityCube` takes its six square faces in left, right, top, bottom, front, back order. Each missing face together with its filling cube forms a contractible type. The face coordinate equivalences express this property and give the cube boundary characterization. `DependentEqualityCube` lifts these constructions over a base cube. [Squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v)

## Verification and scope

Run `make -j8 all integration` and `make -j8 check-isolated` in the Nix development environment. The public client compiles as a separate Dune theory. Open `Tests/Integration/HigherInductives.v` in Proof General or use `dune rocq top Tests/Integration/HigherInductives.v` for its ordinary interactive context. Integration also checks signatures, privacy, computation, universes, exact generated assumptions and preview state. For the full printed terms and the independent kernel trust summary, run `python3 Tests/HIT/audit.py --evidence interfaces.txt --kernel-evidence kernel.txt` in the same built environment. [Audit](../Tests/HIT/audit.py)

**TODO** includes composite words in towers above dimension three, more general moving boundaries, multiple independent changes of incidence in one signature, and a general semantics combining the supported fragments. The ordinary cubical algebra and the derived set-quotient interface are already available for independent mathematical use.

**NOTTODO** covers kernel reduction extensions, computational cubical primitives, computational univalence, upstream typeclasses, a Coq-HoTT compilation dependency, a primitive truncation or sethood axiom, and unrestricted elimination on private carriers. These would change the foundation or duplicate mathematics derived here.

Upstream mathematical material is adapted from the HoTT development team at revision `ce212b6f423124d21020d7829b767b141234945f`. The separate `coq-hott-porting` records retain complete ordered upstream text and individual correspondences. [License](licenses/Coq-HoTT.txt) · [Credits](licenses/Coq-HoTT-credits.txt)
