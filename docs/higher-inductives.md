# Higher inductives, truncations, and quotients

For the command and the mathematical library together, use the following import.

```coq
From HoTTM Require Import Foundation.
```

The same import supplies quiver elimination, the HIT declaration and preview commands, standard presentations, truncations and quotients. Write `Circle.base` and `Circle.loop` for the circle constructors. [Foundational order](../Foundation/Dependencies.md) · [Worked examples](../Tests/Integration/HigherInductives.v)

A quiver, its realization and the mapping property of that realization play different mathematical roles. [Mathematical terminology](HoTTM-manual.md#quivers-and-realizations)

## Quivers and their realizations

A quiver `D : QuiverM` consists of a type of objects `QuiverM.Obj D`, a type of generating arrows `QuiverM.Mor D`, and two maps `@QuiverM.dom D` and `@QuiverM.cod D` from arrows to objects. Build the quadruple with `QuiverM.make Obj Arrow dom cod`. An arrow has a specified direction and there may be several arrows with the same endpoints. HoTTM allows both types to carry higher paths. Mac Lane calls these data objects and arrows in II.7. Adámek, Herrlich and Strecker use vertices and directed edges for the same incidence data in exercise 3A. Leinster also uses source and target for the boundaries of globular cells in §1.4. [Mac Lane, II.7](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Textbooks/Mac_Lane1998CategoriesForTheWorkingMathematician.2ndEdition.pdf#page=61) · [Adámek–Herrlich–Strecker, exercise 3A](https://tac.mta.ca/tac/reprints/articles/17/tr17.pdf#page=40) · [Leinster, §1.4](https://arxiv.org/pdf/math/0305049#page=50)

```coq
From HoTTM Require Import Foundation.

Section Realization.
  Context (D : QuiverM).
  Local Notation G := (FreeEqGrpd D).
  Example realizes (a : QuiverM.Mor D) : QuiverM.dom a = QuiverM.cod a :> G :=
    FreeEqGrpd.mor a.
End Realization.
```

`FreeEqGrpd D` freely realizes the quiver relative to the existing paths in its object and arrow types. `D` itself can stand for `QuiverM.Obj D`, and `QuiverM.dom a` and `QuiverM.cod a` infer `D` from the arrow. Its point constructor `obj` is a coercion from `QuiverM.Obj D` to the realization. The `Eq` in the name refers to the type of `mor a`, the equality between the realized endpoints of the generating arrow `a`. Identity, composition and inversion are operations on paths in the homotopy type `G`. Maps out of the realization specify images for the objects and a path between the prescribed images for each generating arrow. This interpretation uses the groupoidal nature of paths. Lurie discusses the relationship between homotopy types and ∞-groupoids in §1.2.5. [Lurie, §1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=53) · [Primitive realization](../Foundation/FreeEqGrpd.v)

For `R : Relation A B`, an element of `RelatedPair R` records two endpoints and a witness relating them. Its projections are `RelatedPair.dom`, `RelatedPair.cod` and `RelatedPair.witness`. For `R : EndoRelation A`, `EndoRelatedPair R` bundles a generating arrow. At fixed endpoints its witness type `EndoRelatedPair.pred R x y` computes to `R x y`. The constructor `w := EndoRelatedPair.make R x y r` records `r : R x y`. In `FreeEqGrpdRel A R`, the path `FreeEqGrpdRel.mor w` goes from `FreeEqGrpdRel.obj x` to `FreeEqGrpdRel.obj y`. The quiver’s `QuiverM.Obj` and `FreeEqGrpd.obj` coercions are public. The relation presentation uses an object coercion inside its defining section. At an arbitrary external object type `A`, use `FreeEqGrpdRel.obj (R:=R) x`. [Related pairs](../Foundation/Quiver.v) · [Realization](../Foundation/FreeEqGrpd.v) · [Checked public examples](../Tests/HIT/Elimination.v)

| Inputs | Dependent elimination | Point and path rules | Nondependent recursion | Point and path rules |
| --- | --- | --- | --- | --- |
| `QuiverM` | `FreeEqGrpd_rect` | `FreeEqGrpd_compt0`, `FreeEqGrpd_compt1` | `FreeEqGrpd_rec` | `FreeEqGrpd_comp0`, `FreeEqGrpd_comp1` |
| Relation | `FreeEqGrpdRel_rect` | `FreeEqGrpdRel_compt0`, `FreeEqGrpdRel_compt1` | `FreeEqGrpdRel_rec` | `FreeEqGrpdRel_comp0`, `FreeEqGrpdRel_comp1` |

Each point rule reduces to reflexivity. For a variable generating arrow, the path rules identify `apd` or `ap` with the specified morphism method. Both recursors take a target in an arbitrary independent universe. A quiver parameter can be given as `(𝒢:=D)` when the remaining data only specify its object type.

In a proof about `FreeEqGrpd` or another HIT, ordinary data such as a coproduct of edge labels can be inspected with `destruct`. Eliminate the HIT value itself exclusively through its specified interface. Rocq rejects a client's raw `match` or `destruct` on `FreeEqGrpd`. Its eliminator retains the edge method even on a variable input. [Elimination tests](../Tests/HIT/Elimination.v) · [HIT protection tests](../Tests/HIT/Protection.v)

In HoTTM’s default Ltac2 proof mode, `elim g.` selects the dependent rule for the displayed quiver or relation carrier. Supply the point method first and its morphism compatibility proof second. An explicit `elim g using FreeEqGrpdRel_rect.` works as well. Rocq 9.1.1’s native tactic checks private matching before looking up a default scheme, and unfolding the relation carrier yields the primitive. HoTTM selects the appropriate public rule before that reduction. Rocq’s default suffixes are `_sind`, `_ind`, `_rec` and `_rect` for native `SProp`, `Prop`, `Set` and `Type`, respectively. HoTTM’s dependent `_rect` accepts motives in `Type`, including `Set` and `Prop` by cumulativity. Rocq rejects a variable `SProp` family at this interface. In native tactic code with the point method already available, `elim g using (FreeEqGrpdRel_rect P f).` leaves the morphism obligation. [Tactic implementation](../Infra/Tactics/elim.v) · [Rocq 9.1.1 default elimination](https://github.com/rocq-prover/rocq/blob/V9.1.1/tactics/tactics.ml) · [Private-type check](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/tacred.ml) · [Sort-specific lookup](https://github.com/rocq-prover/rocq/blob/V9.1.1/pretyping/indrec.ml)

A vernacular declaration generates its own object and arrow types, constructors and incidence maps. For example, the preview of `Interval` shows `hit__Obj`, `hit__Arrow`, `hit__dom` and `hit__cod` as fields of its quiver. Its public mathematical constructors are `i0`, `i1` and `seg`. [Generator example](../Tests/HIT/InputQuiver.v)

### The homotopy coequalizer

The homotopy coequalizer of `dom, cod : Arrow → Obj` is the realization viewed through its mapping property. A map from the realization to a type `X` amounts to a function `k : Obj → X` together with a chosen path `k (dom a) = k (cod a)` for each `a : Arrow`. In HoTTM’s parallel-map presentation, `Coequalizer Arrow Obj dom cod` has constructors `Coequalizer.incl` and `Coequalizer.cocone`. Its recursor extends this data, computes judgmentally on `Coequalizer.incl`, and satisfies the stated path rule on `Coequalizer.cocone`. This is a mathematical correspondence between presentations. The generated declaration uses its own types of object and arrow labels. [Declaration](../Foundation/BasicHigherInductiveTypes.v) · [Recursor computations](../Tests/HIT/Computations.v)

Kraus and von Raumer call the unrestricted construction a *homotopy coequalizer*. Their relation `R x y` can carry witnesses with distinct mathematical content and need satisfy no equivalence-relation laws. With one object and one generating loop the realization is the circle. The terms *quotient* and *typal quotient* in their discussion belong to the Lean HoTT library. HoTTM’s `SetQuotient R` explicitly applies set truncation to `FreeEqGrpdRel A R`. [Kraus–von Raumer, §I.B (arXiv §1.2), Def. 1 and eqs. (1)–(4)](https://arxiv.org/pdf/1901.06022v2#page=2) · [Set quotient](../Foundation/Quotient.v)

### Canonical cocones

For a sequence, the objects and arrows of the generating quiver both form the sum of the stages. The arrow indexed by `(n,x)` has source `(n,x)` and target `(succ n,f n x)`. The inclusions are the legs of the canonical cocone. The equality `TypeSequence.cocone n x` supplies their compatibility with the transition at this point. Together the legs and the family of these equalities give the whole cocone. A dependent section supplies a lift over each such equality. Its value on an inclusion computes judgmentally, and `TypeSequence.rect_beta_cocone` computes its action on the equality propositionally. [Sequential rules](../Foundation/TypeSequence.v)

For a parallel pair, `Coequalizer.cocone` equates the composites of the two maps with `Coequalizer.incl`. For a span, `Pushout.cocone` expresses agreement of `Pushout.inl` and `Pushout.inr` on the common source. The mapping equivalences extend a cocone to a map and recover its compatibility by applying that map to the generating equality. In a set quotient, `Quotient.cocone` is the image of a relation witness under realization and set reflection. Its mapping property takes set-valued targets. [Coequalizers](../Mathematics/Coequalizers.v) · [Pushouts](../Mathematics/Pushouts.v) · [Set quotients](../Foundation/Quotient.v)

The primitive `FreeEqGrpd.mor` realizes an arrow of any quiver. A circle loop is a chosen self-equality and a suspension meridian identifies its two poles. Inside pushout descent data, `overlap_equiv` identifies the two fibers by univalence and `section_agreement` relates their section values. These are distinct from the compatibility equality in the pushout itself. The span cocone and its universal property are described in the HoTT Book, §6.8. [HoTT Book](https://hott.github.io/book/hott-a4-15-ge428abf.pdf#page=197)

## Declaring a type

With `#[qualified] Higher Inductive`, the carrier names the generated module. The carrier is exported and the constructors and rules are addressed through the module, for example `Coequalizer.incl`, `Coequalizer.cocone` and `Coequalizer.rec_beta_cocone`. The attribute also applies to `Higher Inductive?` previews. [Standard declarations](../Foundation/BasicHigherInductiveTypes.v)

```coq
Higher Inductive ParallelArcs (A : Type) := {
  {| start : ParallelArcs A | finish : ParallelArcs A |};
  arc : A → start = finish :> ParallelArcs A;
}.
```

`Higher Inductive?` accepts the same declaration and prints its normalized signature, quiver realization, constructors, three eliminators, computation rules, and the kernel's universe contexts. It restores the incoming environment. In the `ParallelArcs` example the carrier, constructors and rules are available both unqualified and in `ParallelArcs_HIT`.

The fragment consists of one carrier, a nonempty block of external-argument point constructors and one or more path constructors. Each endpoint is a saturated application of a declared point constructor to external terms. Named parameters and telescope binders may occur in subsequent types and arguments. The parser accepts names, qualified names, universes, named applications, dependent products, arrows, parentheses and native equality. External path expressions admit `p⁻¹%_eq`, `(p⁻¹ · q)%_eq` and `(p · q)⁻¹%_eq`. Scope annotations on these expressions also work in the preview. Declare parameters on the HIT at module or file scope. Use `{ p : H }` or `{| p : H |}` for a singleton. A sum block may begin with `{|` or with a brace and a separate first bar. A trailing bar is optional in either sum form.

```coq
Higher Inductive? PreviewSusp (A : Type) := {
    {
    | pole_n : PreviewSusp A
    | pole_s : PreviewSusp A
    };
    meridian : A → pole_n = pole_s;
  }.
```

For a higher constructor, the optional `:>` names the carrier explicitly. In this example `meridian : A → pole_n = pole_s :> PreviewSusp A;` gives the same normalized signature. An omitted annotation uses the enclosing carrier applied to its parameters in declaration order. An explicit annotation must match that application. Both commands generate the same rules and universes across the two spellings.

The OCaml grammar handles this syntax locally and passes a typed signature tree to Elpi. Elpi checks binding, arities and the ambient carrier, generates the abstract algebra for Rocq elaboration, and computes the displayed algebra. For a point with telescope Γ, a method gives an element in the motive over that point for each γ in Γ. For a generating arrow from l to r, the method is a lift over the realized morphism with the chosen point methods as endpoints. Both `H_rect` and `H_ind` use `Sig.lift` for this data. A constant motive yields recursion. Rocq elaborates and checks the entire realizing declaration. The safety of the guarded eliminator is shared by all signatures. The translation follows the algebra, displayed-algebra and section interpretation for the supported fragment. [Kaposi and Kovács](https://arxiv.org/abs/1902.00297) · [Reference implementation](https://github.com/akaposi/hiit-signatures)

## Computation and assumptions

`H_rect` eliminates into a dependent family of types. `H_ind` specializes to a Rocq proposition-valued motive. `H_rec` eliminates into an ordinary constant type with path-valued methods. Each has a theorem named `H_<rule>_beta_<constructor>`. For point constructors the proof is reflexivity. For higher constructors the dependent rule uses propositional computation of the quiver and the constant rule translates it through transport in a constant family. The standard interface includes interval, circle, suspension, relation-indexed quiver realization, homotopy coequalizer, and pushout.

There are two primitive assumptions. `FreeEqGrpd.mor` supplies the paths for the generating arrows. `FreeEqGrpd_rect` computes judgmentally on `obj`. Its single propositional computation rule, `FreeEqGrpd_compt1`, gives the dependent action of `rect` on `mor`. The realized type and its point constructor are a private-matching inductive and an ordinary constructor. The transparent eliminator matches to a function from its entire method for realized morphisms before applying that method outside the match. A neutral scrutinee retains the method. Fresh signatures specialize this primitive and add zero axioms. Tests compare neutral terms with distinct morphism methods, check judgmental point reduction, and exercise the prohibition on raw matching and scheme generation. The regressions and kernel audit support this implementation contract. A semantic consistency proof for Rocq's private-inductive encoding is a separate metatheoretic question. [Coq-HoTT PR 1758](https://github.com/HoTT/Coq-HoTT/pull/1758) · [Upstream regressions](https://github.com/HoTT/Coq-HoTT/blob/master/test/bugs/github1758.v) · [Rocq private matching](https://rocq-prover.org/doc/v9.1/refman/language/core/variants.html#private-matching-inductive-types)

The object and generating-arrow types occupy independent universes bounded by that of the realization. Packaging them in `QuiverM@{o a}` takes universe `max(o+1,a+1)`. `FreeEqGrpd@{o a h}` takes this quiver as a parameter and can live at any `h` bounding `o` and `a`, including their maximum. The motive level `m` is independent of `h`. In `FreeEqGrpd_rect@{o a h m u}`, the morphism method uses `Sig.lift@{u}` with `h ≤ u` and `m ≤ u`. The generated label types live at the chosen carrier level. Mathematical constructions can instantiate the carrier at the actual input universe. For example, both truncations send `Type@{u}` to `Type@{u}`. Set truncation uses the large space of small proposition-valued predicates internally. Its two higher auxiliary levels support classification and univalence. It uses no resizing principle. [Universe regressions](../Tests/HIT/Universes.v)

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

A contraction `C : ContractibleType` gives `equality_in_contractible_type x y : ContractibleType` and `contractible_type_prop C : HProp`. For `r : ∑ B : Type, SplitEpi C B`, the carrier of `@retract_contr C r` computes to `r.1`. The propositions `contractibility_prop A` and `propositionality_prop A` carry the defining predicates themselves. For `P Q : HProp`, `iff_hprop_eq P Q` identifies their carrier types given a pair of implications. Use `hprop_ext` for equality in the type of bundled propositions. Import `HoTTM.Foundation.Truncation` for the predicate `truncated`, its closure under equivalence and dependent products, and its applications to dependent lifts and squares. [Contractibility](../Foundation/Homotopy.v) · [Logic](../Foundation/Logic.v) · [Truncation](../Foundation/Truncation.v)

## Cubical equalities

In `EqualitySquare p p' p0 p1`, the arguments are the top, left, right and bottom edges. The top and left edges share a source. The right and bottom edges share a target. `EqualitySquare.boundary s` gives `p · p0 = p' · p1`, and `EqualitySquare.of_boundary` is the equivalence from this equality to a square. Transposition reverses the boundary equality. In `EqualitySquare.naturality h p`, the components of the homotopy occupy the top and bottom edges, so the boundary is the inverse of `Homotopy.naturality h p`. Horizontal and vertical pasting compose the corresponding outer edges. The center of each `EqualitySquare.fill_*` contraction supplies the missing edge together with its square. [Squares](../Foundation/EqualitySquare.v)

`DependentEqualitySquare B s` takes four lifts in the same order and computes to a square in the fiber over a reflexive base. `EqualityCube` takes its six square faces in left, right, top, bottom, front, back order. Each missing face together with its filling cube forms a contractible type. The face coordinate equivalences express this property and give the cube boundary characterization. `DependentEqualityCube` lifts these constructions over a base cube. [Squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v)

## Verification and scope

Run `make -j8 all integration` and `make -j8 check-isolated` in the Nix development environment. The public client compiles as a separate Dune theory. Open `Tests/Integration/HigherInductives.v` in Proof General or use `dune rocq top Tests/Integration/HigherInductives.v` for its ordinary interactive context. Integration also checks signatures, privacy, computation, universes, exact generated assumptions and preview state. For the full printed terms and the independent kernel trust summary, run `python3 Tests/HIT/audit.py --evidence interfaces.txt --kernel-evidence kernel.txt` in the same built environment. [Audit](../Tests/HIT/audit.py)

**TODO** includes recursive higher constructors, higher-dimensional signature translation, broader surface terms, and a general semantics of supported extensions. The ordinary cubical algebra and the derived set-quotient interface are already available for independent mathematical use.

**NOTTODO** covers kernel reduction extensions, computational cubical primitives, computational univalence, upstream typeclasses, a Coq-HoTT compilation dependency, a primitive truncation or sethood axiom, and unrestricted elimination on private carriers. These would change the foundation or duplicate mathematics derived here.

Upstream mathematical material is adapted from the HoTT development team at revision `ce212b6f423124d21020d7829b767b141234945f`. The separate `coq-hott-porting` records retain complete ordered upstream text and individual correspondences. [License](licenses/Coq-HoTT.txt) · [Credits](licenses/Coq-HoTT-credits.txt)
