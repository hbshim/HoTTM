# Doing mathematics in HoTTM

This manual accompanies a working revision of HoTTM. The foundation, proof tools and downstream mathematics continue to evolve. The two arithmetic developments and general topology are experimental.

Start with the object you want to construct and the type of observation you want to make of it. To compute a function on residue classes, specify it on numbers and prove that it respects the relation. To compute a function on a pushout, specify it on both summands **and** give the equality between their values at each point of the overlap. These two constructions both identify points. Their elimination principles give different answers to the question “what data define a map out?”

Dependent type theory supplies an internal language of objects, families, maps and equalities. HoTTM uses its categorical content to choose statements. A cocone supplies maps to a common target and compatibilities along the diagram arrows. The colimit’s universal property explains how these data extend to a map. A geometric realization can motivate the construction. Reasoning internally uses the equalities and elimination rule available for that particular object. For a sequential diagram, `TypeSequence.incl` gives the canonical legs and `TypeSequence.cocone` gives their compatibility.

When two representations describe one object, first seek its identity principle. For types, `ua e : A = B` allows substitution in an arbitrary family, including families of operations and laws. For structured objects one must also identify the transported structure. For example, `topology_ext` compares two topologies on an already fixed carrier by mutual inclusion of their open sets. When the map itself is data, as in a universal property, an explicit equivalence records both directions. Ordinary `rewrite` substitutes along an identification. For a representation with a specified equivalence, computations can use its forward and inverse maps. Trocq also treats relations that supply only the direction a theorem needs. [Topology](../Mathematics/Topology/Spaces.v) · [Worked transfer](#transfer)

## Mathematical language

| Type-theoretic terminology | Categorical or mathematical terminology |
| --- | --- |
| Type | Object |
| Term | Element |
| Function | Morphism |
| Type family | Indexed family |
| Dependent function | Section |
| Dependent sum | Total object |
| Dependent product | Object of sections |
| Product type | Product |
| Sum type | Coproduct |
| Unit type | Terminal object |
| Empty type | Initial object |
| Identity type | Equality type |
| Reflexivity | Identity morphism |
| Path concatenation | Composition of equalities |
| Path inverse | Inverse equality |
| Based path induction | Domain-based or codomain-based equality elimination |
| Transport | Substitution |
| Action on paths | Functorial action on equalities |
| Dependent path | Lift |
| Homotopy | Pointwise equality |
| Function extensionality | Equality of maps from pointwise equality |
| Path square | Equality square |
| Path cube | Equality cube |
| Inductive type | Initial algebra (where applicable) |
| Induction principle | Extension of sections from generators |
| Recursion principle | Extension from generators |
| Computation rule | Agreement on generators |
| Excluded middle for propositions | Every proposition is decidable |
| Double-negation elimination for propositions | A proposition follows from its double negation |
| Propositional truncation | Reflection into propositions |
| Set truncation | Reflection into sets |
| Graph quotient | Free generation of an equality groupoid |
| Vertex | Object |
| Edge | Morphism |
| Type-valued hom-family with identities, composition, unit and associativity laws | Category |
| Category with inverses and inverse laws | Groupoid |
| Hom-types small in a universe $U$ | Locally $U$-small category |
| Object type and hom-types small in $U$ | $U$-small category |
| Set-truncated hom-types | Category with hom-sets |
| Sequential colimit point constructor | Cocone leg |
| Sequential colimit glue | Cocone (compatibility equality) |
| Coequalizer or pushout glue | Cocone compatibility |
| Equivalence between sets | Bijection |
| Univalence | Identification of types through equivalence |
| Indexed morphism type | Arrows with prescribed domain and codomain |
| Fibre of a morphism map | Lifts with fixed endpoints |
| Homotopy pullback | Pullback with a specified comparison |
| Lift of a dependent sum projection | Equality after substitution in the fibre |

[Terminology dictionary](terminology.md) · [Examples and source references](#mathematical-reading-notes)

HoTTM uses `eq` or `equality` in new names for synthetic equality. The conventional term *path* appears in the dictionary for readers coming from homotopy type theory.

## Using the manual

A qualified field names its role within a mathematical object. For example, `Equiv.inverse` is the inverse map, and `Equiv.unit` supplies one of its homotopies. An equality such as `residue_eq_fin` identifies underlying types, while `residue_fin_equiv` supplies the maps that compute on representatives. [Mathematical naming guide](naming.md)

| To develop… | Start here |
| --- | --- |
| A proof that changes an index, function or representation | [Substitution](#substitution) |
| A bundle with operations and laws, or a predicate on an existing operation | [Structures](#structures) |
| A set quotient, a descended operation, or a proof about two quotient variables | [Quotients](#quotients) |
| A type presented by objects and generating equalities | [Presentations](#presentations) |
| A commuting square, a category of maps, or a pullback | [Categories](#categories) |
| A proof with a difficult motive or long path composite | [Proofs](#proofs) |
| A declaration that must work at specified levels | [Universes](#universes) |
| A complete algebra, universal property, coherence argument, or transfer | [Developments](#developments) |
| An import, notation, or command while editing | [Reference](#reference) |

The Rocq blocks in this manual form one file in reading order. Open the [companion](examples/Manual.v) to step through them in Proof General. Run the following from the repository root to compile it, compare every displayed Rocq block with the file and check the introductory table against the dictionary. The examples use the project's Rocq 9.1.1 environment and HoTTM's `-noinit` setup. [Build environment](build-portability.md)

```sh
nix develop --command make -j8 integration
```

```rocq
From HoTTM Require Import Foundation.
```

The public foundation supplies `Prod Inductive`, numerals, equality, univalence, propositional excluded middle, transfer and higher inductive declarations alongside the mathematical library. It includes `NaturalNumber.nat_add` for the running example. In signatures, `{x : A}` is inferred and `(x : A)` is supplied. Use `@name` to see or supply every parameter. [Foundational order](../Foundation/Dependencies.md)

## Classical logic

Use `lem P` when an argument splits on a proposition `P : HProp`. It supplies either a witness of `P` or a map from `P` to the empty type. In the first case `dne P` returns that witness. In the second case a witness of `¬ ¬ P` gives a contradiction. Thus `lem` is the accepted axiom and `dne` is a transparent theorem. For an arbitrary type `A`, deciding the proposition `merely A` leaves the inhabitant truncated. Selecting representatives from families of merely inhabited sets would require a further principle. Equality types at higher types still have their full structure. [Logical foundation](../Foundation/Logic.v) · [Propositional reflection](../Foundation/PropositionalTruncation.v) · [HoTT Book, chapter 3](https://homotopytypetheory.org/book/)

```rocq
Check lem : LEM.
Check dne : DNE.
Print Assumptions lem_eq_dne.
Print Assumptions cotransitivity_implies_negative_transitivity.
Print Assumptions negative_transitivity_implies_cotransitivity.
```

`lem_eq_dne` identifies two *specifications*. Its proof converts an arbitrary witness of either principle into a witness of the other, independently of the axiom. In the two relation theorems, only the converse uses `lem`. Rocq also lists the older univalence and graph principles on which the terms depend. The same test distinguishes the constructive `projection_open`, which takes decisions for comparison with a fixed index, from `projection_open_classical`, which obtains them from `lem` for a set of indices. [Relation laws](../Foundation/RelationalComposition.v) · [Product projections](../Mathematics/Topology/Products.v)

## Substitution

An equality `p : x = y` belongs to the identity type in `Type`. The HoTT literature also calls it a path. Write `refl x` for the reflexive equality at `x`. Read `(p · q)%_eq` from left to right and `p⁻¹%_eq` from the displayed target back to the source. Three operations cover most substitutions.

| What varies | Operation | Result |
| --- | --- | --- |
| A function value in a fixed type | `ap f p` | `f x = f y` |
| An element `u : B x` | `transport B p u` | An element of `B y` |
| A dependent section `s : ∏ x, B x` | `apd s p` | `Sig.lift B p (s x) (s y)` |

Read `Sig.lift B p u v` as $p_*u=v$. When comparing pairs in $\sum_{a:A}B(a)$, first choose `p` between their first components, then compare their second components **over that path**. `Sig.eq_of_lift` assembles the pair equality. The forward map of `sigma_eq_equiv` disassembles it. This same operation supplies many of the coherence witnesses in a quotient or a pushout.

```rocq
Section Substitution.
  Context {A : Type} {x y : A} (p : x = y)
          (B : A → Type) (u : B x) (v : B y).

  Definition carry : B y.
  Proof. rewrite p in u. exact u. Defined.
  Definition join_pairs (q : Sig.lift B p u v) :
    (x, u) = (y, v) :> (∑ a, B a) := Sig.eq_of_lift p q.
  Definition inspect_pairs (z w : ∑ a, B a) (q : z = w) :=
    sigma_eq_equiv z w q.
  Definition carry_back : transport B p⁻¹%_eq (transport B p u) = u.
  Proof. revert u. elim p using eq_rect. intros a t. exact (refl t). Defined.
End Substitution.

Section SubstitutingFunctions.
  Context {A : Type} {B : A → Type} (f g : ∏ a, B a) (h : f ∼ g).
  Definition same_function : f = g.
  Proof. rewrite <- (funext f g). exact h. Defined.
  Definition same_observations : happly same_function = h := happly_funext f h.
  Definition change_goal_type : (f ∼ g) = (f = g) := funext f g.
End SubstitutingFunctions.

Definition extend_section {A B : Type} (e : A ≃ B) (P : B → Type)
  (s : ∏ a, P (e a)) : ∏ b, P b := equiv_rect e P s.
Definition pull_property {A B : Type} (e : A ≃ B) (P : Type → Type) : P A → P B :=
  transport P (ua e).
```

In `carry`, rewriting the hypothesis gives an element of the new fibre by based equality elimination. In `carry_back`, `u` lives in the fiber over the source of `p`. Moving it into the goal lets `eq_rect` vary that source and bring the corresponding element along. The base case asks for $t=t$ in the fiber over an arbitrary `a`. With a fixed source `x` and motive `P : ∏ y, x = y → Type`, use `eq_dom_rect x P d y p`. With fixed target `x` and motive `P : ∏ y, y = x → Type`, use `eq_cod_based_rect x P d y p`. `eq_unbased_rect` is a parsing alias for `eq_rect`. [Equality principles](../Foundation/Equality.v)

For functions, a homotopy `h : f ∼ g` supplies one path per argument. `funext_equiv f g` is an equivalence whose forward map sends `h` to a path between functions. `happly` evaluates a path between functions pointwise. `happly_funext f h` and `funext_happly f p` give the two round trips. Use `funext f g` when the *types of evidence themselves* need to be identified. The `same_function` and `change_goal_type` declarations show the difference in their results. [Function extensionality](../Foundation/Equivalence.v)

For a specific `e : A ≃ B`, use `e a` to move a value forward and `Equiv.inverse e b` to move it back. Their laws have directions `Equiv.unit e a : a = Equiv.inverse e (e a)` and `Equiv.counit e b : e (Equiv.inverse e b) = b`. Compose $A\xrightarrow{e}B\xrightarrow{d}C$ as `(d ∘ e)%_equiv`. To construct an equivalence from two functions and two inverse homotopies, use the tactic `equiv_from_qinv` as in [Structures](#structures). It supplies the additional coherence field of the library equivalence.

To eliminate over an equivalent presentation, `equiv_rect e P s b` moves `s (Equiv.inverse e b)` along the counit. Use `equiv_rect_beta e P s a` for agreement at `e a`. For a family indexed by a *type*, `ua e : A = B` allows ordinary transport, as in `pull_property`. `idtoequiv` takes a type equality back to an equivalence and `ua_counit e` identifies the result at `ua e` with `e`. Use the explicit map of `e` when its reduction matters. The [transfer development](#transfer) shows what happens under a function arrow.

## Structures

Suppose an algorithm iterates a self-map and you want to retain a designated fixed point. The data are a point $x:A$, an endomorphism $f:A\to A$, and a path $f(x)=x$. The last field depends on both earlier fields. A single flat declaration provides a bundle, accessors and types for the data needed to complete a proposed endomorphism.

```rocq
Module FixedPoints.
Prod Inductive FixedMap (A : Type) := pack {
  point : A;
  step : A → A;
  fixed : step point = point
}.

Definition stationary (A : Type) (a : A) : FixedMap A :=
  FixedMap.pack A a (id A) (refl a).
Definition iterate_twice {A : Type} (m : FixedMap A) :
  FixedMap.step m (FixedMap.step m (FixedMap.point m)) = FixedMap.point m :=
  (ap (FixedMap.step m) (FixedMap.fixed m) · FixedMap.fixed m)%_eq.

Example complete_step (A : Type) (f : A → A) :
  FixedMap.step_pred A f = (∑ x : A, f x = x) := refl _.
Example admissible_law (A : Type) (x : A) (f : A → A) :
  FixedMap.pred A x f = (f x = x) := refl _.

Definition replacement {A : Type} (x : A) (f : A → A) {s t : f x = x} (p : s = t) :
  FixedMap.pack A x f s = FixedMap.pack A x f t := ap (FixedMap.pack A x f) p.

Definition as_pairs (A : Type) : FixedMap A ≃ (∑ f : A → A, ∑ x : A, f x = x).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ m ↦ (FixedMap.step m, (FixedMap.point m, FixedMap.fixed m));
             QuasiInvertibleMap.inverse := λ w ↦ FixedMap.pack A w.2.1 w.1 w.2.2;
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro m. elim m using FixedMap.FixedMap_rect. intros x f s. exact (refl _).
  - intro w. elim w using Sig.Sig_rect. intros f z.
    elim z using Sig.Sig_rect. intros x s. exact (refl _).
Defined.

Derive Completions FixedMap.FixedMap.
Derive Admissibilities FixedMap.FixedMap.
Check fixed_completion.
Check step_admissible.
End FixedPoints.
```

`FixedMap.pack A x f s` builds an instance. Each brace field becomes a projection on a receiver, so the type of `FixedMap.fixed m` already mentions `FixedMap.step m` and `FixedMap.point m`. In `iterate_twice`, applying the endomorphism to its fixed-point path produces the first half of the proof. `FixedMap.FixedMap_rect` exposes the three fields in order. Namespaced projections allow another structure to have a field called `point`. A coercion field uses `:>`, as the carrier of `HProp` does. Without an explicit constructor name the default here would be `FixedMap.Build_FixedMap`. [Structure declarations](mathematical-structures.md)

**Use the generated predicate to ask what is missing.** `FixedMap.step_pred A f` computes to $\sum_{x:A} f(x)=x$. A term of it completes `f` to the structure. `FixedMap.pred A x f` computes to the type of the law, so a proof of it is an admissible final field. The two `refl` examples make those statements judgmental. The rule examines a field's transitive dependencies. If other fields remain after fixing the dependencies and candidate, `_pred` returns their completion in declaration order, including an earlier independent field. When the dependencies and candidate account for every field, the predicate gives the field’s declared type. This rule also governs the final `S.pred`. There is no need to define or keep a second predicate in sync. [Predicate generation](derive-predicates.md)

`Derive Completions S.` and `Derive Admissibilities S.` request one interpretation for every field and place the names in the calling module. A completion with several remaining fields is a right-nested dependent sum, with one field it is that field's type, and with none it is `One.One`. `Derive Predicates S.` gives the standard `_pred` choice for an existing eligible inductive. With named constructor binders in place of brace fields, the generator still builds predicates. Use braces when clients also need projections. See [Limits](#limits) for declarations inside a section.

**Compare bundles at the right level.** `replacement` gives a path of bundles from a path between two proofs of the fixed-point law. In an arbitrary type $A$ those proofs can carry data. For a general comparison, `as_pairs` identifies the structure with a dependent sum. The forward direction exposes a completion of its endomorphism. The inverse packages it, and the two induction proofs check the round trips. Apply `ap` or `equiv_injective` along this equivalence and use `sigma_eq_equiv` to compare data and transported laws. An equivalence between the underlying carrier types of two structured objects requires an additional comparison of their operations and laws to give a structure-preserving map. The declaration command itself supplies the projections and predicates. The [residue monoid](#residues) shows how to put independently proved laws into the same interface.

A reflexive relation on `A` bundles an endorelation with a witness on the diagonal. For a fixed `R : Relation A A`, the witness type is `ReflexiveRelation.pred R`. The bundle `equality_equivalence_relation A` supplies all three equivalence laws for equality. Its reflexivity witness at `x` computes to `refl x`. [Relation laws and their proof projections](mathematical-structures.md#relation-witnesses)

`TransitiveIncomparabilityRelation.pred R` expresses transitivity of the incomparability induced by `R`. Together with irreflexivity of `R`, it makes that induced relation an equivalence relation. [Incomparability](mathematical-structures.md#incomparability)

## Quotients

### Decide what the identifications should mean

A directed edge can become a path in a space, a proof that two classes in a set coincide, or part of the evidence for a proposition. Choose the construction from what a consumer of your object must be able to observe.

| Desired object | Input | What it takes to map out |
| --- | --- | --- |
| `FreeEqGrpd D` | Object and arrow types with domain and codomain | Images of vertices and a path for each arrow. The target may have higher paths. |
| A `Higher Inductive` presentation | Named point constructors and generating paths | Methods for the points and images of the named paths. The command gives these methods constructor-specific names. |
| `PropTrunc A`, written mathematically $\lVert A\rVert_{-1}$ | An arbitrary type | A function from `A` into a proposition. Every two inhabitants of the truncation are equal. |
| `SetTrunc A`, written $\lVert A\rVert_0$ | An arbitrary type | A function from `A` into a set. Points can stay distinct. Parallel paths become equal. |
| `SetQuotient R` | A type `A` and `R : A → A → Type` | A representative map into a set plus equality of outputs for each generator. |
| Effective quotient of `R` | In addition, `R : PropRelation A A` and an equivalence-relation witness | The same quotient together with a way to decode a path of classes back into `R a b`. |

In the graph construction, `D` itself carries incidence data. Its realization carries the freely generated equality paths, including inverses and composites. Equivalently, this describes the homotopy coequalizer of its domain and codomain maps from arrows to vertices. Paths already present in its vertex and arrow types also act. A relation `R` has a graph with vertices `A` and arrows `RelationPair.make A A R a b r : rel_hom R`. The resulting `FreeEqGrpdRel A R` retains the generating paths as paths in a type. Passing to its set truncation gives `SetQuotient R`. Two parallel relation witnesses can matter to a map out of the graph realization. In the set quotient, two paths between the same classes are themselves equal. [Graph realization](../Foundation/FreeEqGrpd.v) · [Set quotient](../Foundation/Quotient.v)

Importing `Foundation` makes the graph-aware `elim` available. Reopening `NaturalNumber` later selects its ordinary elimination notation. The first example deliberately reopens it inside a module and uses the named graph eliminator. After the module closes, the second example uses `elim` to obtain the vertex and edge methods. [Limits](#limits)

```rocq
Module GraphImports.
Import HoTTM.Foundation.NaturalNumber.
Section WithNaturalNumberReopened.
  Context (D : Graph) (P : FreeEqGrpd D → Type)
          (v : ∏ x : D, P (FreeEqGrpd.obj x))
          (e : ∏ a : Graph.arrow D, Sig.lift P (FreeEqGrpd.mor a) (v (Graph.dom a)) (v (Graph.cod a))).
  Definition interpret (z : FreeEqGrpd D) : P z.
  Proof. Fail elim z. exact (FreeEqGrpd_rect P v e z). Defined.
End WithNaturalNumberReopened.
End GraphImports.
```

```rocq
Module Graphs.
Definition edge_graph : Graph :=
  Graph.make Two One (λ _ ↦ Two.zero) (λ _ ↦ Two.one).
Definition endpoint (b : Two) : FreeEqGrpd edge_graph := @FreeEqGrpd.obj edge_graph b.
Definition crossing : endpoint Two.zero = endpoint Two.one :=
  @FreeEqGrpd.mor edge_graph One.pt.

Section Interpret.
  Context (D : Graph) (Y : Type) (k : D → Y)
          (w : ∏ a, k (Graph.dom a) = k (Graph.cod a)).
  Definition realize := FreeEqGrpd_rec (𝒢 := D) Y k w.
  Example on_vertices (x : D) : realize (FreeEqGrpd.obj x) = k x := refl _.
  Example on_edges (a : Graph.arrow D) : ap realize (FreeEqGrpd.mor a) = w a :=
    FreeEqGrpd_comp1 (𝒢 := D) Y k w a.
  Definition realize_family (P : FreeEqGrpd D → Type) (s : ∏ x : D, P (FreeEqGrpd.obj x))
    (t : ∏ a : Graph.arrow D, Sig.lift P (FreeEqGrpd.mor a) (s (Graph.dom a)) (s (Graph.cod a)))
    (z : FreeEqGrpd D) : P z.
  Proof. elim z. exact s. exact t. Defined.
End Interpret.
End Graphs.
```

In `edge_graph` there is a generating arrow from zero to one. `crossing` equates their *images* in the realization. Giving it the type `Two.zero = Two.one` would erase the distinction between a vertex and its image. `realize_family` shows what replaces the arrow equality for a varying target. The two chosen values must agree after transport along the generating edge. Use `FreeEqGrpd_compt1` for the dependent edge equation and `FreeEqGrpd_comp1` for the ordinary one. The relation-indexed versions have the prefix `FreeEqGrpdRel_`.

### Retain or hide a witness

Use `∃ a, P a` when a later algorithm will project a witness. In BasicTypes this is a witness-carrying dependent sum, also written `∑ a, P a`. Use `exists_merely P` to assert mere existence. It is the bundled proposition on the propositional truncation of that sum. A consumer that only has to prove another proposition can use the hidden witness inside the recursor. A function that returns a chosen `a` needs more data.

```rocq
Definition remember_witness {A : Type} (P : A → Type) (x : A) (w : P x) : ∃ a, P a :=
  Sig.exists P x w.
Definition hide_witness {A : Type} (P : A → Type) (w : ∃ a, P a) : exists_merely P :=
  ptr w.
Definition use_hidden {A : Type} {P : A → Type} (H : HProp) (k : ∏ x, P x → H) :
  exists_merely P → H := PropTrunc_rec (HProp.witness H) (λ w ↦ k w.1 w.2).
Definition map_components {A B : Type} (s : is_set B) (f : A → B) :
  SetTrunc A → B := SetTrunc_rec s f.
```

Here `HProp.witness H` is the witness that any two elements of `H` agree. For `map_components` the weaker condition `is_set B` suffices because the input is set-truncated. The dependent variants `PropTrunc_rect` and `SetTrunc_rect` take a family, a proof that each fiber has the required truncation level, and a section on the original points. `quotient_surjective R` gives mere existence of a representative of each class. This supports proposition-valued arguments without choosing representatives globally. The concrete classifier below will produce a choice from additional arithmetic data. [Propositional truncation](../Foundation/PropositionalTruncation.v) · [Set truncation](../Foundation/Truncation.v) · [Images and relational composition](../Foundation/RelationalComposition.v)

### Build a set of observations

We will construct $\mathbb N/{\sim}$, where $m\sim n$ means they have the same parity. The observable is a bit. Recursion from a set quotient into bits asks for `is_set Two`. Here is a short independent proof so the example requires no discrete-equality assumption. Encode equality of equal bits by the unit type and equality of different bits by the empty type. The code in each case is a proposition. Decode a code back to a path by the four cases. Path induction shows that decoding the encoding of a path returns the original path. Thus two paths encode into a proposition and decoding that agreement identifies them.

```rocq
Module ModTwo.

Definition code (b : Two) : Two → HProp :=
  Two.Two_rect (λ _ ↦ Two → HProp)
    (Two.Two_rect (λ _ ↦ HProp) unit_prop empty_prop)
    (Two.Two_rect (λ _ ↦ HProp) empty_prop unit_prop) b.

Definition diagonal (b : Two) : code b b.
Proof. elim b using Two.Two_rect. exact One.pt. exact One.pt. Defined.

Definition encode {b c : Two} (p : b = c) : code b c :=
  transport (λ t ↦ HProp.carrier (code b t)) p (diagonal b).

Definition decode (b c : Two) : code b c → b = c.
Proof.
  elim b using Two.Two_rect.
  - elim c using Two.Two_rect.
    + exact (λ _ ↦ refl Two.zero).
    + intro z. elim z using Zero_rect.
  - elim c using Two.Two_rect.
    + intro z. elim z using Zero_rect.
    + exact (λ _ ↦ refl Two.one).
Defined.

Definition decode_encode {b c : Two} (p : b = c) : decode b c (encode p) = p.
Proof.
  elim p using eq_rect. intro x. elim x using Two.Two_rect.
  - exact (refl (refl Two.zero)).
  - exact (refl (refl Two.one)).
Defined.

Definition bit_set : is_set Two :=
  λ b c p q ↦ ((decode_encode p)⁻¹ ·
    ap (decode b c) (HProp.witness (code b c) (encode p) (encode q)) ·
    decode_encode q)%_eq.
```

`distinguish` below will use the *same* code at unequal endpoints. To adapt this quotient to a target for which you already have a sethood proof, use that proof in the recursor and skip the encoding argument.

### Present the relation and its classes

Let the parity of zero be the zero bit and flip the bit at every successor. `bit_add` computes addition modulo two on bits. Its first-coordinate flip law makes ordinary addition compatible with taking parity. This is the arithmetic content that will justify binary descent.

```rocq
Definition flip : Two → Two :=
  Two.Two_rect (λ _ ↦ Two) Two.one Two.zero.
Definition bit_add : Two → Two → Two :=
  Two.Two_rect (λ _ ↦ Two → Two) (id Two) flip.
Definition parity : ℕ → Two :=
  Nat.Nat_rect (λ _ ↦ Two) Two.zero (λ _ b ↦ flip b).

Definition add_flip (b c : Two) : bit_add (flip b) c = flip (bit_add b c).
Proof.
  elim b using Two.Two_rect.
  - exact (refl (flip c)).
  - elim c using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one).
Defined.

Definition parity_add (n m : ℕ) : parity (nat_add n m) = bit_add (parity n) (parity m).
Proof.
  elim n using Nat.Nat_rect.
  - exact (refl (parity m)).
  - intros k ih. exact ((ap flip ih · (add_flip (parity k) (parity m))⁻¹)%_eq).
Defined.

Definition same (n m : ℕ) := parity n = parity m.
Definition parity_relation (n m : ℕ) : HProp := {| HProp.carrier := same n m; HProp.witness := bit_set _ _ |}.
Definition parity_equivalence : EquivalenceRelation.relation_pred same :=
  ((λ n ↦ refl (parity n)), ((λ n m p ↦ p⁻¹%_eq), (λ n m k p q ↦ (p · q)%_eq))).

Definition Q := SetQuotient same.
Definition class_of : ℕ → Q := @quot ℕ same.
Definition one := Nat.succ Nat.zero.
Definition three := Nat.succ (Nat.succ one).
Example three_is_one : class_of three = class_of one :=
  @Quotient.cocone ℕ same three one (refl Two.one).
```

There are two presentations of the same relation here. `same n m` is a type, which suffices to form `Q` and `Quotient.cocone`. `parity_relation n m` also records that this type is a proposition. Reflexivity, symmetry and transitivity of `same` come from reflexivity, inversion and composition of paths between bits. We use this bundle only at the step which recovers the original relation. Forming the quotient does not require those three proofs.

The reduction of `parity three` and `parity one` makes `refl Two.one` a *relation witness*. Applying `Quotient.cocone` turns it into a path of classes. For a relation with generators in only one direction, paths of classes can also be reversed or composed. This explains why a general typed relation has no decoder back to its original witness type.

### Define an observable, then decode equality

To define `Q → B`, supply `Quotient.rec R B hB f respect`. The obligation at `r : R a b` is `f a = f b`. In this example the relation was chosen so that `r` already has that type. The two computation checks below have different proofs. At a representative, computation is judgmental. On a path generator, the library supplies an equality about `ap` of the descended map.

```rocq
Definition read_bit : Q → Two :=
  Quotient.rec same Two bit_set parity (λ n m r ↦ r).
Example read_point (n : ℕ) : read_bit (class_of n) = parity n := refl _.
Example read_edge (n m : ℕ) (r : same n m) :
  ap read_bit (@Quotient.cocone ℕ same n m r) = r :=
  Quotient.rec_beta_cocone same Two bit_set parity (λ a b s ↦ s) n m r.

Definition recover (n m : ℕ) (p : class_of n = class_of m) : same n m :=
  (quotient_effective parity_relation parity_equivalence n m).1 p.
Definition distinguish (p : class_of Nat.zero = class_of one) : Zero :=
  encode (recover Nat.zero one p).
Definition class_paths (n m : ℕ) : same n m ≃ (class_of n = class_of m) :=
  quotient_eq_equiv parity_relation parity_equivalence n m.
```

For $R:A\to A\to\mathrm{HProp}$ with `e : EquivalenceRelation.relation_pred (λ a b ↦ HProp.carrier (R a b))`, `quotient_effective R e a b` gives $( [a]=[b])\leftrightarrow R(a,b)$. Apply `.1` to recover the relation and `.2` to build a class equality. `quotient_eq_equiv` packages the equivalence in the other displayed direction. Applied to $[0]=[1]$, decoding gives a path between unequal bits. Its encoding is an element of `Zero`. This proves the classes distinct and spells out what information the quotient retained. [Effectiveness](../Foundation/RelationalComposition.v)

The factorization theorem `Quotient.maps_equiv` packages the same map-out construction as an equivalence between `(SetQuotient R → B)` and pairs of a representative map with its respect proof, given `is_set B`. To send classes to classes for two different relations, use `quotient_map R S f h` with `h : ∏ a b, R a b → S (f a) (f b)`. `quotient_map_id` and `quotient_map_compose` give its identity and composition laws. When the relation is the kernel of a set-valued map, `quotient_factor_injective` uses both directions of the kernel comparison to show the induced map is injective. [Map-out and quotient maps](../Foundation/Quotient.v) · [Kernel factorization](../Foundation/RelationalComposition.v)

### Descend a family or prove a property

If a value above `[n]` lives in `P ([n])`, values at `n` and `m` need not have the same type. Use `Quotient.rect R P sets k respect`. Give `sets : ∏ x, is_set (P x)` and a lift `Sig.lift P (Quotient.cocone r) (k n) (k m)` for each generator. The point rule is judgmental and `Quotient.rect_beta_cocone` computes `apd` on a generator propositionally.

Take a palette `B` depending on the observed bit. An assignment on representatives may put even and odd numbers in completely different types. Its compatibility can be proved over equality of *bits*, where the palette is defined. `read_edge` and `lift_reindex_eq_equiv` re-express this compatibility over the path between *classes*. For an ordinary proposition about classes, the simpler `quotient_ind_prop` asks just for the proof at each representative. Its proposition witness supplies coherence on every relation witness.

```rocq
Definition descend_colors (B : Two → Type) (sets : ∏ b, is_set (B b))
  (k : ∏ n, B (parity n))
  (respect : ∏ n m (r : same n m), Sig.lift B r (k n) (k m)) :
  ∏ x : Q, B (read_bit x) :=
  Quotient.rect same (λ x ↦ B (read_bit x)) (λ x ↦ sets (read_bit x)) k
    (λ n m r ↦ Equiv.inverse (lift_reindex_eq_equiv read_bit B (read_edge n m r)) (respect n m r)).

Definition double_flip (b : Two) : flip (flip b) = b.
Proof. elim b using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one). Defined.
Definition class_period (x : Q) : flip (flip (read_bit x)) = read_bit x :=
  quotient_ind_prop
    (λ z ↦ {| HProp.carrier := flip (flip (read_bit z)) = read_bit z; HProp.witness := bit_set _ _ |})
    (λ n ↦ double_flip (parity n)) x.
```

The argument `k` can be any such assignment, including one defined by a procedure on numbers. The proof `class_period` illustrates the proposition-valued case. Equality in a set of bits supplies proof irrelevance of the target predicate. The arithmetic work is `double_flip`.

### Descend an operation in each variable

A putative addition `[n] + [m] := [n+m]` must respect replacement of either input. In the left proof, compare the parities of the two sums by factoring through `bit_add` and applying the given equality in its first coordinate. The right proof uses the second coordinate. After that, ordinary quotient addition needs one library call.

```rocq
Definition congr_left (n n' : ℕ) (r : same n n') (m : ℕ) :
  same (nat_add n m) (nat_add n' m) :=
  (parity_add n m · ap (λ b ↦ bit_add b (parity m)) r · (parity_add n' m)⁻¹)%_eq.
Definition congr_right (n m m' : ℕ) (r : same m m') :
  same (nat_add n m) (nat_add n m') :=
  (parity_add n m · ap (bit_add (parity n)) r · (parity_add n m')⁻¹)%_eq.

Definition plus : Q → Q → Q :=
  quotient_binary_operation (R := same) nat_add congr_left congr_right.
Example plus_point (n m : ℕ) : plus (class_of n) (class_of m) = class_of (nat_add n m) :=
  refl _.
```

`quotient_binary_operation` turns each of the two congruences into a class equality for you. For a different *fixed* set `B`, use `quotient_descend2 hB f left right` directly. Its two witnesses end in equalities in `B`. You do not need a relation on `B`. To prove a binary law *about* quotient arguments, use `quotient_ind_prop2` when the result is a proposition. Section [Residues](#residues) uses the ternary variant for associativity.

### Descend into a family depending on both classes

For a genuinely varying codomain, fix `P : Q → Q → Type`. To give a term of `∏ x y, P x y` with `Quotient.rect2 R P h d l k`, supply the following data.

| Input | Mathematical obligation |
| --- | --- |
| `h x y` | The fiber $P(x,y)$ is a set. |
| `d a b` | A value in $P([a],[b])$. |
| `l a a' b r` | Transport `d a b` in $x\mapsto P(x,[b])$ along `Quotient.cocone r` to `d a' b`. The witness `r` relates `a` to `a'`. |
| `k a b b' r` | Transport `d a b` in $y\mapsto P([a],y)$ along `Quotient.cocone r` to `d a b'`. Here `r` relates `b` to `b'`. |

There is a consistency question where both representatives change. After one descent the remaining compatibility is an equality in a set fiber, hence a proposition. The library extends that compatibility by proposition-valued induction. This is why the interface needs the two directional lifts and no separately supplied square.

For a concrete family take $P(x,y)=(\mathrm{read}(x)=\mathrm{read}(y))\to\mathbf 2$. When the bits agree there are two possible constant answers. When they differ, the input to an answer is impossible. The fiber therefore really depends on the indices. Our section returns the common bit whenever it is asked. On representatives it returns the first bit. Changing the first representative changes that output by `r`. Changing the second changes the domain of the function while leaving its constant value fixed. Both changes appear in the code.

```rocq
Definition lift_answer {X : Type} (D : X → Type) {x y : X} (p : x = y)
  {b c : Two} (e : b = c) :
  Sig.lift (λ z ↦ D z → Two) p (λ _ ↦ b) (λ _ ↦ c).
Proof. elim p using eq_rect. intro z. exact (ap (λ t : Two ↦ λ _ : D z ↦ t) e). Defined.

Definition answer (x y : Q) : (read_bit x = read_bit y) → Two :=
  Quotient.rect2 same (λ u v ↦ (read_bit u = read_bit v) → Two)
    (λ u v ↦ forall_is_set (λ _ ↦ bit_set))
    (λ n m _ ↦ parity n)
    (λ n n' m r ↦ lift_answer (λ z ↦ read_bit z = parity m)
      (@Quotient.cocone ℕ same n n' r) r)
    (λ n m m' r ↦ lift_answer (λ z ↦ parity n = read_bit z)
      (@Quotient.cocone ℕ same m m' r) (refl (parity n))) x y.

Example answer_point (n m : ℕ) (p : parity n = parity m) :
  answer (class_of n) (class_of m) p = parity n := refl _.

End ModTwo.
```

`lift_answer` generalizes the index, eliminating its path until the function domains agree. At that point `ap` of the constant-function constructor proves exactly the required equality. The check `answer_point` holds with a symbolic `n`, `m` and proof `p`. This is a check of the operation on two arbitrary representatives, beyond evaluation on the two numeral examples. The [completed monoid and classification](#residues) now use `plus`, ordinary induction on representatives, and the quotient proof principles without doing another dependent descent.

## Presentations

### Describe a presented type by its maps out

Use `Higher Inductive` for points and specified paths between those points. Put the point declarations in a brace block, separate alternatives with a vertical bar, then list the named path constructors. Each endpoint is a fully applied declared point constructor, possibly applied to external expressions. Parameters such as `(A : Type) (B : A → Type)` are allowed. Point and path arguments can depend on earlier external arguments. Use `:> Carrier` to make the type of the endpoint equality explicit. Declare the presentation at file or module level. [Command syntax](higher-inductives.md#declaring-a-type) · [Checked input forms](../Tests/HIT/Syntax.v)

The library already exports `Interval`, `Circle`, `Suspension`, `Coequalizer` and `Pushout`. The examples declare the five shapes under different names inside `Presentations` so you can edit a signature and see exactly which later proof changes. For instance, substituting `Circle_rec_beta_loop` for `Ring_rec_beta_turn` gives the corresponding edge rule for the shipped circle. [Standard declarations](../Foundation/BasicHigherInductiveTypes.v)

### Interval and dependent interpolation

An interval has two points and a directed path between them. Reversing its ends determines the images of the two points. The image of the generating path must run in the reverse direction. `Higher Inductive?` checks the complete declaration and prints its normalized presentation, realization, constructors, methods, computation rules and universe contexts. It rolls back the declaration. `Fail Check Line.` below checks that the preview left the name available.

```rocq
Module Presentations.
Higher Inductive? Line := {
  {| left_end : Line | right_end : Line };
  along : left_end = right_end :> Line;
}.
Fail Check Line.
Higher Inductive Line := {
  {| left_end : Line | right_end : Line };
  along : left_end = right_end :> Line;
}.

Definition backwards : Line → Line := Line_rec Line right_end left_end along⁻¹%_eq.
Example starts_at_right : backwards left_end = right_end := refl _.
Example reversed_edge : ap backwards along = along⁻¹%_eq :=
  Line_rec_beta_along Line right_end left_end along⁻¹%_eq.

Definition interpolate (P : Line → Type) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : ∏ z, P z := Line_rect P l r s.
Example interpolate_edge (P : Line → Type) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : apd (interpolate P l r s) along = s :=
  Line_rect_beta_along P l r s.
Definition logic_section (P : Line → Prop) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : ∏ z, P z := Line_HIT.Line_ind P l r s.
```

For a presentation `H`, choose `H_rec` to map to one type, `H_rect` to construct a section of a type family, and `H_ind` for a family into Rocq's `Prop`. Each expects a method per point and a method per edge, in declaration order. An ordinary edge method is a path. A dependent edge method is a `Sig.lift` along the generator, including for `H_ind`. The default command also exposes the declarations in `H_HIT`. With `#[qualified] Higher Inductive`, the operations live in the carrier’s module, as in `Pushout.rec`. `logic_section` illustrates the qualified spelling and the actual `Prop` motive. Use `HProp` and its carrier for a homotopy proposition in the mathematical library.

A point method computes by conversion, so `refl _` suffices in `starts_at_right`. The `H_rec_beta_edge` theorem computes `ap` of the recursor on an edge. Its dependent counterpart `H_rect_beta_edge` computes `apd`. Names such as `Line_rect_beta_left_end` also record the point rules. This difference matters immediately in the following endomorphism of a circle.

### Circle and suspension

A map out of a circle with marked point $b$ and loop $\ell$ is specified by a point $y$ and a loop at $y$. Send the point to itself and the loop to $\ell\cdot\ell$. On a suspension of $A$, there are two pole methods and one path method for *each* $a:A$. As an application, send both poles to the marked point of our circle and label each meridian by its own loop.

```rocq
Higher Inductive Ring := {
  { mark : Ring };
  turn : mark = mark :> Ring;
}.
Definition twice_around : Ring → Ring := Ring_rec Ring mark (turn · turn)%_eq.
Example twice_at_mark : twice_around mark = mark := refl _.
Example winding : ap twice_around turn = (turn · turn)%_eq :=
  Ring_rec_beta_turn Ring mark (turn · turn)%_eq.
Fail Definition winding_by_conversion : ap twice_around turn = (turn · turn)%_eq := refl _.

Higher Inductive Poles (A : Type) := {
  {| upper : Poles A | lower : Poles A };
  cross : A → (upper = lower) :> Poles A;
}.
Definition label_arcs {A : Type} (label : A → (mark = mark)) : Poles A → Ring :=
  @Poles_rec A Ring mark mark label.
Example upper_label {A : Type} (label : A → (mark = mark)) :
  label_arcs label upper = mark := refl _.
Example labelled_crossing {A : Type} (label : A → (mark = mark)) (a : A) :
  ap (label_arcs label) (cross a) = label a :=
  @Poles_rec_beta_cross A Ring mark mark label a.
```

The expected failure of `winding_by_conversion` tests the precise boundary between the two forms of computation. Unfolding twice-around at the point yields `mark`. Computing its action on `turn` requires `Ring_rec_beta_turn`. In the suspension, `label` is part of the map specification and `labelled_crossing` recovers its value on any chosen meridian. The recursor can target a space with nontrivial loops. No sethood obligation occurs here.

### Coequalize a pair of maps

Given $f,g:A\rightrightarrows B$, a map out of their homotopy coequalizer consists of $k:B\to Y$ together with a homotopy $k f\sim k g$. On natural numbers, take $f$ to be the identity and $g$ to add two. Parity descends because flipping a bit twice restores it. Point computation yields the color of an input number. The edge computation recovers the specified periodicity proof.

```rocq
Higher Inductive Coeq (A B : Type) (f g : A → B) := {
  { image : B → Coeq A B f g };
  identify : ∏ a : A, image (f a) = image (g a) :> Coeq A B f g;
}.
Definition plus_two (n : ℕ) := Nat.succ (Nat.succ n).
Definition periodic (n : ℕ) : ModTwo.parity n = ModTwo.parity (plus_two n).
Proof.
  change (ModTwo.parity n = ModTwo.flip (ModTwo.flip (ModTwo.parity n))).
  generalize (ModTwo.parity n). intro b. elim b using Two.Two_rect.
  - exact (refl Two.zero).
  - exact (refl Two.one).
Defined.
Definition color : Coeq ℕ ℕ (id ℕ) plus_two → Two :=
  @Coeq_rec ℕ ℕ (id ℕ) plus_two Two ModTwo.parity periodic.
Example color_point (n : ℕ) : color (image n) = ModTwo.parity n := refl _.
Example color_edge (n : ℕ) : ap color (identify n) = periodic n :=
  @Coeq_rec_beta_identify ℕ ℕ (id ℕ) plus_two Two ModTwo.parity periodic n.
```

Compare this construction with `ModTwo.Q`. The coequalizer specifies identifications $n=n+2$ and admits maps into arbitrary types carrying specified witnesses. Our quotient specifies equality of observed parities and includes a proof of sethood. Identifying these two *presentations* after a suitable truncation would itself be a theorem. The map `color` needs only the coequalizer eliminator.

### Form the pushout of a span

For $A\xleftarrow{f}C\xrightarrow{g}B$, keep a copy of each leg's codomain and connect the two copies at every $c:C$.

```rocq
Higher Inductive JoinSpan (A B C : Type) (f : C → A) (g : C → B) := {
  {| incl_l : A → JoinSpan A B C f g | incl_r : B → JoinSpan A B C f g };
  seam : ∏ c : C, incl_l (f c) = incl_r (g c) :> JoinSpan A B C f g;
}.
End Presentations.
```

To extend functions `l : A → Y` and `r : B → Y`, supply a path `l (f c) = r (g c)` for every `c`. In [Pushouts](#pushouts) we use these actual constructors, compute on both inclusions and the seam, and prove that restriction and extension are inverse equivalences. The construction works with arbitrary target `Y`.

The present command takes a single carrier, externally indexed point data and generating **one-dimensional** equalities. The arguments to a point constructor come from types already available when the declaration is made. Occurrences of the new carrier as such an argument, a constructor between parallel generating paths, and truncation constructors lie outside the implemented input language. Use the library's derived truncations and quotients directly. Cubical squares in [Categories](#categories) are ordinary mathematical objects with their own eliminators. [Checked signature restrictions](../Tests/HIT/Syntax.v) · [Examples of rejected declarations](#limits)

## Categories

### Ordinary and univalent categories

An indexed graph supplies an object type and a family of morphism types. `Category` adds identities, composition, and their laws. To work with ordinary categories, `has_hom_sets C` expresses that equalities between parallel morphisms are propositions. For objects to be identified by their isomorphisms requires a separate hypothesis, `categorically_univalent C`. Its comparison sends the reflexive equality to the identity isomorphism. In a univalent category with hom-sets each object equality is a set. Automorphisms can still be distinct. [Foundational interface](../Foundation/Category.v) · [Functor categories and sets](../Mathematics/CategoryTheory/FunctorCategories.v)

The Yoneda equivalence evaluates a transformation at an identity. Its inverse sends an element to all its functorial images. Applied in the opposite category this gives the fully faithful embedding into presheaves. Taking the image on objects constructs a univalent category with a fully faithful, essentially surjective inclusion of the original category. Its object universe can grow. [Representability](../Mathematics/CategoryTheory/Representability.v) · [Univalent completion](../Mathematics/CategoryTheory/UnivalentCompletion.v)

A limit is a terminal cone. The family of arrows factorizing each cone, together with their leg equations, is contractible. In a univalent category the type of limiting cones is a proposition. Transposing cone legs under an adjunction proves that right adjoints preserve limits. For a diagram of sets the limiting set consists of compatible tuples. [Limits](../Mathematics/CategoryTheory/Limits.v) · [Adjunctions](../Mathematics/CategoryTheory/Adjunctions.v)

Import `From HoTTM.Mathematics Require Import CategoryTheory.` for the subject. Its examples include the Kleisli adjunction and the discrete and indiscrete adjoints of the underlying-set functor. The two constructions use the same naturality laws for transposing a morphism. [Monads](../Mathematics/CategoryTheory/Monads.v) · [Topological spaces](../Mathematics/CategoryTheory/TopologicalSpaces.v) · [Compiled examples](../Tests/Integration/OrdinaryCategoryTheory.v)

### first_witness choose the morphisms

In a type $A$, each path has an inverse and each function acts on paths by `ap`. `ap_concat` compares the image of a composite with the composite of the images. A homotopy $h:f\sim g$ assigns a path to each object. For `p : x = y` these data form the following square.

```text
 f x ───── h x ─────▶ g x
  │                     │
ap f p                ap g p
  │                     │
  ▼                     ▼
 f y ───── h y ─────▶ g y
```

`EqualitySquare (h x) (ap f p) (ap g p) (h y)` has edges in **top, left, right, bottom** order. `EqualitySquare.naturality h p` fills it. For a square `s : EqualitySquare t l r b`, `EqualitySquare.boundary s` reads $t\cdot r=l\cdot b$. Thus the displayed naturality boundary goes from `h x · ap g p` to `ap f p · h y`. `Homotopy.naturality h p` gives the reverse direction. `EqualitySquare.of_boundary` is an equivalence from that boundary equality to the type of fillings. It can be applied to construct a square. `EqualitySquare.transpose` exchanges the axes and `EqualitySquare.boundary_transpose` computes the resulting inverse boundary. [Path algebra](../Foundation/Equality.v) · [Homotopies](../Foundation/Homotopy.v) · [Squares](../Foundation/EqualitySquare.v)

To paste side by side, the first right edge must match the second left edge. `EqualitySquare.paste_horizontal` concatenates the top and bottom edges. `EqualitySquare.paste_vertical` similarly requires matching bottom and top. If two edge expressions agree by a proved law, use `EqualitySquare.change_edges α β γ δ` with an equality from each old edge to its replacement, then apply the resulting equivalence to the square. For horizontal parallel paths use `EqualitySquare.horizontal_eq` and for vertical parallel paths use `EqualitySquare.vertical_eq`. `EqualitySquare.horizontal_id p` has `p` on both vertical sides. `EqualitySquare.vertical_id p` has `p` on both horizontal sides. The [pasted naturality proof](#naturality) exercises these orientations.

### Pullbacks and dependent sides

For maps $f:A\to C$ and $g:B\to C$, an element of `Pullback.object g f` consists of a pair $(a,b)$ and an equality $f(a)=g(b)$. The universal equivalence `pullback_universal` takes a map into the pullback to its two legs and their pointwise comparison. Its inverse assembles these three data. Pulling back again is governed by `Pullback.paste`. [Base change](../Foundation/BaseChange.v)

For a varying fiber $B(a)$, a section $s$ sends a base path $p$ to `apd s p`. A homotopy of sections therefore has a **dependent square** over the base square. The second example states its full type. The four fiber edges sit over the four base edges in the same order.

```rocq
Module Cones.
Definition mediate {T A B C : Type} {f : A → C} {g : B → C}
  (l : T → A) (r : T → B) (w : ∏ t, f (l t) = g (r t)) : T → Pullback.object g f :=
  @Pullback.assemble T B A C g f (l,(r,w)).
Example cone_edge {T A B C : Type} {f : A → C} {g : B → C}
  (l : T → A) (r : T → B) (w : ∏ t, f (l t) = g (r t)) (t : T) :
  (mediate l r w t).2.2 = w t := refl _.
Definition mapping_in (T : Type) {A B C : Type} (f : A → C) (g : B → C) :=
  @pullback_universal T B A C g f.
End Cones.

Section ADependentSquare.
  Context {A : Type} {B : A → Type} (s t : ∏ a, B a) (h : s ∼ t).
  Example compare_sections {a b : A} (p : a = b) :
    DependentEqualitySquare B (EqualitySquare.horizontal_id p) (h a) (apd s p) (apd t p) (h b) :=
    DependentEqualitySquare.naturality h p.
End ADependentSquare.
```

`DependentEqualitySquare B s` takes four dependent lifts. On a completely reflexive base square it specializes to a square in the fiber. `EqualityCube` takes six squares in **left, right, top, bottom, front, back** order. Its naturality theorem in [Naturality](#naturality) compares two images of a square and supplies a naturality square on each side. `DependentEqualityCube B cube` takes six dependent faces over those base faces. A missing edge together with a square filling three given sides forms a contractible type (`EqualitySquare.fill_left` and its other orientations). Likewise `EqualityCube.fill_front` and the other face operations give a missing face together with its cube. Contractibility includes the filler among the data being solved for. These results do not assert that arbitrary parallel paths agree. [Dependent squares](../Foundation/EqualitySquare.v) · [Cubes](../Foundation/EqualityCube.v) · [Dependent cubes](../Foundation/EqualityCube.v)

### Ordinary maps and natural transformations

The bundled `Category` takes an indexed hom-family with identities, composition, two units and associativity. The object and hom universes are independent. For a chosen universe $U$, local smallness concerns the size of the hom-types, and smallness of the presentation also concerns its object type. Requiring each hom-type to be a set gives the ordinary hom-set condition. For an arbitrary type $A$, `EqGrpd A` uses its equality types as homs. For the category of sets below, the morphisms are functions and the homs are sets by function extensionality.

For fixed $T$, postcomposition defines the endofunctor $X\mapsto (T\to X)$. Evaluation at $t:T$ is a natural transformation to the identity.

```rocq
Module OrdinaryMaps.
Prod Inductive SetObject := pack { carrier :> Type; sethood : is_set carrier }.
Definition arrow (X Y : SetObject) := X → Y.
Definition sets : Category :=
  @Category.Build_Category {| IndexedGraph.obj := SetObject; IndexedGraph.hom := arrow |}
    (λ X ↦ id X) (λ X Y Z g f ↦ (g ∘ f)%_function)
    (λ _ _ f ↦ refl f) (λ _ _ f ↦ refl f) (λ _ _ _ _ h g f ↦ refl _).
Section Evaluate.
  Context (T : Type) (t : T).
  Definition power (X : SetObject) : SetObject :=
    SetObject.pack (T → X) (forall_is_set (λ _ ↦ SetObject.sethood X)).
  Definition post {X Y : SetObject} (f : arrow X Y) : arrow (power X) (power Y) :=
    λ u ↦ (f ∘ u)%_function.
  Definition powers : Functor sets sets :=
    @Functor.Build_Functor sets sets (@GraphMap.Build_GraphMap sets sets power (@post))
      (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).
  Definition evaluation : NaturalTransformation powers (Functoriality.identity sets) :=
    @NaturalTransformation.Build_NaturalTransformation sets sets powers (Functoriality.identity sets)
      (λ X u ↦ u t) (λ _ _ _ ↦ refl _).
End Evaluate.
End OrdinaryMaps.
```

The naturality witness for evaluation is equality of maps between sets. Specializing the same square construction to `EqGrpd A` gives `EqualitySquare`. [Categorical cells and natural transformations](../Foundation/GroupoidAlgebra.v) · [Equality, diagrams and lifts](categorical-equality.md)

## Proofs

### Choose a motive before choosing a tactic

For a path `p : x = y`, first decide which endpoints may vary. Move related hypotheses back into the conclusion with `revert` when their types must vary too. `eq_elim? p.` tries the installed elimination schemes on the current goal and displays the applicable commands, the endpoints each fixes, and the resulting reflexivity goals. The query restores the original state, including universe assignments. `eq_elim p.` acts when exactly one scheme applies. For several choices, select the displayed `elim p using …` whose motive matches the mathematics. For a blocked motive, inspect local variables depending on the endpoints or `p` and generalize the ones that must move. [Equality elimination](equality-elimination.md)

The selector tries the general `eq_rect` and fixed-source `eq_dom_rect`, as well as `eq_rec` for small targets, `eq_ind` for `Prop` and `eq_sind` for `SProp` when applicable. It takes a *local identifier*. One can always supply a named principle directly, including the fixed-target `eq_cod_based_rect`. In `fixed_source` below the remaining goal is `P x (refl x)`. In `action_of_id`, both source-fixed and two-endpoint induction work. The explicit two-endpoint choice produces a reflexivity case at every `z`.

```rocq
Module ProofChoices.
Definition fixed_source {A : Type} (x y : A) (p : x = y)
  (P : ∏ z, x = z → Type) (d : P x (refl x)) : P y p.
Proof. eq_elim? p. eq_elim p. exact d. Defined.

Definition action_of_id {A : Type} {x y : A} (p : x = y) : ap (id A) p = p.
Proof.
  eq_elim? p. Fail eq_elim p.
  elim p using eq_rect. intro z. refl (refl z).
Defined.

Example expose_midpoint {A : Type} {a b c : A} (p : a = b) (q : b = c) : a = c.
Proof. lhs b. exact p. exact q. Defined.
Example start_on_right {A : Type} {a b c : A} (p : b = a) (q : b = c) : a = c.
Proof. rhs b. exact q. inverse. exact p. Defined.

Example trim {A : Type} {a b c d : A} (p : a = b) (s t : b = c) (q : c = d)
  (h : (p · s · q)%_eq = (p · t · q)%_eq) : s = t.
Proof. cancel_concat? in h. cancel_concat in h. exact h. Defined.
Example add_border {A : Type} {a b c : A} (p : a = b) (q r : b = c) (h : q = r) :
  (p · q)%_eq = (p · r)%_eq.
Proof. cancel_concat?. cancel_concat. exact h. Defined.
Example unwind {A : Type} {a b c : A} (p : a = b) (q : b = c) :
  (p⁻¹ · (p · q))%_eq = q.
Proof. simplify_concat?. simplify_concat. refl. Defined.

Example build_pair {A B : Type} (a : A) (b : B) : A × B.
Proof. construct. exact a. exact b. Defined.
Example pair_eq {A : Type} {B : A → Type} (s t : ∑ a, B a)
  (p : s.1 = t.1) (q : Sig.lift B p s.2 t.2) : s = t.
Proof. sig_eq_elim. exact (p, q). Defined.
Example equivalence_induction {A B : Type} (e : A ≃ B) (x : A) : B.
Proof. pathelim e. intro p. exact (transport (id Type) p x). Defined.
Example exact_endpoint {A : Type} (a : A) : id A a = a.
Proof. Fail refl. refl a. Defined.
Example empty_case (A : Type) (z : Zero) : A.
Proof. contradiction z. Defined.
End ProofChoices.
```

### Read the remaining goal

| Task | Syntax in a proof | What to do next |
| --- | --- | --- |
| Prove an identity at the displayed endpoint | `refl.` or `refl a.` | The first uses exact endpoint matching. The second elaborates `refl a` and checks it by conversion. `exact_endpoint` demonstrates when the explicit form helps. |
| Insert an intermediate endpoint `m` into `x = y` | `lhs m.` or `rhs m.` | `lhs` asks first for `x = m` and then `m = y`. `rhs` presents the second goal first. A convertible endpoint can be changed directly. |
| Substitute an equality | `rewrite p.`, `rewrite <- p in H.`, `rewrite p at 2.` | Rocq selects the indicated occurrences. Their replacement must form a well-typed family. |
| Reverse a goal | `inverse.` | Prove `y = x` to obtain `x = y`. |
| Remove a shared path context | `cancel_concat?.` then `cancel_concat.` | Cancel a maximal shared prefix, then suffix, on the two sides. At least one side must contain a concatenation. Solve the residual equality, even if it is reflexive. |
| Cancel inside a hypothesis | `cancel_concat? in h.` or `cancel_concat in h.` | The latter replaces `h` by its residual equality. If later types depend on the proof `h`, copy it first and cancel in the copy. Internal common factors cannot be cut across different boundaries. |
| Simplify groupoid identities | `simplify_concat?.` then `simplify_concat.` | Unit laws, inverse pairs and reassociation simplify each side of the *goal*. Inspect the residual and finish it. |
| Construct the next layer of data | `construct.` | Constructor arguments become goals, including arguments on which later fields depend. In `build_pair` they are `A` and `B`. |
| Construct an equality of dependent pairs | `sig_eq_elim.` | Supply the pair consisting of a first-component path and the second-component lift over it. For a direct computing constructor use `Sig.eq_of_lift`. |
| Induct on a supplied equivalence | `pathelim e.` | Prove the motive at `idtoequiv p` for each type path `p`. Continue with path induction if needed. To move one element, `e x` is simpler. |
| Use an impossible case | `contradiction.` or `contradiction z.` | The first asks for `Zero`. The second supplies `z : Zero` to empty elimination. |
| Eliminate an element of a graph realization | `elim z.` or `elim z using FreeEqGrpd_rect.` | With the graph tactic imported, give the point method, then the compatible dependent edge method. For relation presentations use `FreeEqGrpdRel_rect`. |
| Prove equality of types from an equivalence | `ua.` | The goal becomes an equivalence. The opt-in transfer commands are exercised in [Transfer](#transfer). |

`simpl` and `cbn` compute ordinary constructor cases, including `ap f (refl x)` and `transport B (refl x) u`. Concatenating two reflexivities computes. With a symbolic `p`, use `Eq.unit p : (refl x · p)%_eq = p` and `Eq.counit p : p = (p · refl y)%_eq` in their actual directions. A check by `refl` at constructors and a check on an open term answer different questions. For example, `answer_point` holds for variable representatives, whereas `winding_by_conversion` fails even for the named generating loop. [Tactic behavior](tactics.md) · [Reduction checks](../Tests/Integration/FoundationalReduction.v)

## Universes

The foundation leaves minimization to `Set` disabled. Compare discharged types at strictly ordered levels when a universe matters to a mathematical interface. [Universe policy and measurements](universe-minimization.md)

Leave universes inferred in most proofs. In `read_bit`, the representative type, codomain, relation and sethood witness determine the instance needed at that use. Make levels explicit at a *boundary* you intend other developments to use, for example a square that must stay in the universe of its vertices, an eliminator with a motive above that universe, or a quotient whose relation is larger than its representatives.

```rocq
Module Levels.
Set Printing Universes.
About SetQuotient.
About EqualitySquare.
About Suspension_rect.
Unset Printing Universes.

Definition small_square@{u |} {A : Type@{u}} {a b c d : A}
  (t : eq@{u} a b) (l : eq@{u} a c) (r : eq@{u} b d) (s : eq@{u} c d) :
  Type@{u} := EqualitySquare@{u} t l r s.
Definition square_elimination@{u m |} := @EqualitySquare_rect@{u m}.
Definition closed_suspension@{h a m k | a <= h, h <= k, m <= k} :=
  @Suspension_rect@{h a m k}.
Definition quotient_levels@{u v h i j | u <= h, v <= h, h < i, i < j} :=
  @SetQuotient@{u v h i j}.
Definition extensionality_levels@{i j k h | i <= k, j <= k, k < h} :=
  @funext_equiv@{i j k h}.
Definition large_target@{h m | h < m} := @Interval_rec@{h m m}.
Definition small_target@{h m | m < h} := @Interval_rec@{h m h}.
Fail Definition oversized_edge@{v e | v < e} := @FreeEqGrpd@{v e v}.
Prod Inductive Marked@{u |} (A : Type@{u}) := { at_point : A }.
Definition marked_level@{u |} (A : Type@{u}) : Type@{u} := Marked@{u} A.

Module TypeLabels.
  Monomorphic Universe label_level.
  Higher Inductive Tagged := {
    { tag : Type@{label_level} → Tagged };
    turn_tag : ∏ X : Type@{label_level}, tag X = tag X :> Tagged;
  }.
  Fail Definition too_small := Tagged@{label_level}.
End TypeLabels.
End Levels.
```

`Set Printing Universes.` followed by `About name.` displays both the ordered arguments and the constraints. `Check @name.` exposes implicit term arguments as well. A successful `Definition name@{… | …} := @constant@{…}.` with a closed universe context checks that the listed assumptions suffice. The negative clients in this block check that a contradictory level assignment actually fails.

| Construction | How to read its levels |
| --- | --- |
| `EqualitySquare@{u}` | The four edges use `eq@{u}` on `A : Type@{u}` and the filling lies in `Type@{u}`. `EqualitySquare_rect@{u m}` permits a motive in an independent universe `m`. |
| `Marked@{u}` | A structure storing an element of `A : Type@{u}` can itself live in `Type@{u}`. Storing a *type* as a field can require a successor. Generated completions must also accommodate the types they package. |
| `SetQuotient@{u v h i j}` | Representatives live at `u`, relation witnesses at `v`, the quotient at `h`. The current declaration also has internal upper levels with $u,v\le h<i<j$. Let Rocq infer them when only the carrier and quotient sizes matter. |
| `funext_equiv@{i j k h}` | The domain and fibers fit in a common function-space level `k`, with $i,j\le k<h$. Typing `h` strictly above `k` matters in a pinned small client. |
| `Suspension_rect@{h a m k}` | A parameter whose elements are stored on edges fits below the carrier ($a\le h$). The motive `m` can lie above or below `h`. The common level `k` bounds both. |
| `FreeEqGrpd@{v e h}` | Vertices and generating arrows both fit below the realization. `oversized_edge` tries to realize larger arrows in the smaller vertex universe. |

When Rocq says two universe levels are inconsistent, inspect the *carrier, stored data and elimination target* separately. An instance on a graph uses a different ordering from an instance on `FreeEqGrpdRel`. Print the declaration you called. If the error occurs at a rule application, inspect the rule as well as the carrier. Try the call with inferred universes, then pin one closed client expressing the bound that your mathematics actually requires. `TypeLabels.Tagged` shows the distinction between storing `x : A` and storing `A : Type@{label_level}` as an input. The latter stores elements of the universe itself and forces the carrier above `label_level`. Its annotation is on the input sort. A generated carrier exposes its inferred levels to clients. [Universe and computation clients](../Tests/HIT/Universes.v) · [Quotient declaration](../Foundation/Quotient.v) · [Square declaration](../Foundation/EqualitySquare.v)

## Developments

### Residues

We now finish the specification of $\mathbb N/2$. The class of zero is the identity, addition descends, and for all $x,y,z$ we want $(x+y)+z=x+(y+z)$. Each law is a path in the set `Q`, hence a proposition. It suffices to prove these paths at representatives. The left unit computes because `nat_add` recurses on its first argument. The right unit and associativity require induction on that argument. The statement `adding_odd_twice` applies the resulting *bundled* operation to $[1]$ and $[3]$.

```rocq
Module ResidueAlgebra.
Import ModTwo.

Prod Inductive Monoid (A : Type) := make {
  carrier_set : is_set A;
  zero : A;
  op : A → A → A;
  left_unit : ∏ x, op zero x = x;
  right_unit : ∏ x, op x zero = x;
  assoc : ∏ x y z, op (op x y) z = op x (op y z)
}.

Definition add_zero (n : ℕ) : nat_add n Nat.zero = n.
Proof.
  elim n using Nat.Nat_rect. exact (refl Nat.zero).
  intros k ih. exact (ap Nat.succ ih).
Defined.

Definition add_assoc (n m k : ℕ) : nat_add (nat_add n m) k = nat_add n (nat_add m k).
Proof.
  elim n using Nat.Nat_rect. exact (refl _).
  intros a ih. exact (ap Nat.succ ih).
Defined.

Definition equal_classes (x y : Q) : HProp := {| HProp.carrier := x = y; HProp.witness := quotient_is_set same x y |}.
Definition zero_class := class_of Nat.zero.
Definition residues : Monoid Q :=
  Monoid.make Q (quotient_is_set same) zero_class plus
    (quotient_ind_prop (λ x ↦ equal_classes (plus zero_class x) x) (λ n ↦ refl (class_of n)))
    (quotient_ind_prop (λ x ↦ equal_classes (plus x zero_class) x)
      (λ n ↦ ap class_of (add_zero n)))
    (quotient_ind_prop3 (λ x y z ↦ equal_classes (plus (plus x y) z) (plus x (plus y z)))
      (λ n m k ↦ ap class_of (add_assoc n m k))).

Example adding_odd_twice : Monoid.op residues (class_of one) (class_of three) = zero_class :=
  @Quotient.cocone ℕ same (nat_add one three) Nat.zero (refl Two.zero).

Definition pick : Two → ℕ := Two.Two_rect (λ _ ↦ ℕ) Nat.zero one.
Definition read_pick (b : Two) : parity (pick b) = b.
Proof. elim b using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one). Defined.
Definition representative : ∏ x : Q, x = class_of (pick (read_bit x)) :=
  quotient_ind_prop (λ x ↦ equal_classes x (class_of (pick (read_bit x))))
    (λ n ↦ @Quotient.cocone ℕ same n (pick (parity n)) (read_pick (parity n))⁻¹%_eq).
Definition classification : Q ≃ Two :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := read_bit; QuasiInvertibleMap.inverse := λ b ↦ class_of (pick b);
                     QuasiInvertibleMap.unit := representative; QuasiInvertibleMap.counit := read_pick |}.
End ResidueAlgebra.
```

The `Monoid` in this example includes its carrier's sethood, two unit laws, and associativity. Its multiplication happens to be addition, so the identity field is named `zero`. `quotient_ind_prop3` lifts the associativity proof. At a triple of representatives the obligation is the image of `add_assoc` under `class_of`. No proof about arbitrary representatives is hidden in the constructor of `residues`.

Finally `pick` chooses zero or one according to the bit. The counit of `classification` follows by the two cases of a bit. The unit on an arbitrary class follows by quotient induction, using `Quotient.cocone` and `read_pick` at representatives. Thus $Q\simeq\mathbf 2$ as **types**, with explicit maps both ways. It gives a usable normal form and the choice of a representative particular to this quotient. The distinctness proof in [Quotients](#quotients) uses the more generally applicable effectiveness theorem.

### Pushouts

For the span in [Presentations](#presentations), write $Z=A\sqcup_C B$. For every target $Y$ we will construct

$$
(Z\to Y)\ \simeq\ \sum_{l:A\to Y}\ \sum_{r:B\to Y}\ \prod_{c:C} l(f(c))=r(g(c)).
$$

Here the local notation `target_cocones` denotes the type of triples of two legs and their agreement. In the standard pushout, `Pushout.cocone c` denotes the compatibility at one overlap point. That component matters even after the two functions are fixed. Restricting `k : Z → Y` evaluates it on each inclusion and applies it to every seam. Extending a cocone runs the generated recursor with precisely those three pieces of data.

```rocq
Module PushoutMaps.
Import Presentations.
Section Span.
  Context {A B C : Type} (f : C → A) (g : C → B) (Y : Type).
  Local Notation Z := (JoinSpan A B C f g).
  Local Notation line := (@seam A B C f g).
  Local Notation target_cocones := (∑ l : A → Y, ∑ r : B → Y, ∏ c, l (f c) = r (g c)).
  Definition restrict (k : Z → Y) : target_cocones :=
    (λ a ↦ k (incl_l a), (λ b ↦ k (incl_r b), λ c ↦ ap k (line c))).
  Definition extend (d : target_cocones) : Z → Y :=
    @JoinSpan_rec A B C f g Y d.1 d.2.1 d.2.2.
  Definition seam_rule (d : target_cocones) (c : C) : ap (extend d) (line c) = d.2.2 c :=
    @JoinSpan_rec_beta_seam A B C f g Y d.1 d.2.1 d.2.2 c.
  Example left_rule (d : target_cocones) (a : A) : extend d (incl_l a) = d.1 a := refl _.
  Example right_rule (d : target_cocones) (b : B) : extend d (incl_r b) = d.2.1 b := refl _.

  Definition restrict_extend (d : target_cocones) : restrict (extend d) = d.
  Proof.
    elim d using Sig.Sig_rect. intros l v. elim v using Sig.Sig_rect. intros r w.
    apply (ap (λ k : ∏ c, l (f c) = r (g c) ↦ ((l, (r, k)) : target_cocones))).
    exact (funext_equiv _ _ (seam_rule (l, (r, w)))).
  Defined.

  Definition extend_restrict (k : Z → Y) : extend (restrict k) = k.
  Proof.
    rewrite <- (funext _ _).
    refine '(@JoinSpan_rect A B C f g (λ z ↦ extend (restrict k) z = k z)
      (λ a ↦ refl (k (incl_l a))) (λ b ↦ refl (k (incl_r b))) _).
    intro c. refine '(lift_eq_maps_equiv (f := extend (restrict k)) (g := k) (line c) _ _ _).
    lhs ((ap k (line c))⁻¹ · refl _ · ap k (line c))%_eq.
    - exact (ap (λ p ↦ (p⁻¹ · refl _ · ap k (line c))%_eq) (seam_rule (restrict k) c)).
    - simplify_concat. exact (refl _).
  Defined.

  Definition mapping_out : (Z → Y) ≃ target_cocones :=
    quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := restrict; QuasiInvertibleMap.inverse := extend;
                       QuasiInvertibleMap.unit := λ k ↦ (extend_restrict k)⁻¹%_eq;
                       QuasiInvertibleMap.counit := restrict_extend |}.
End Span.
End PushoutMaps.
```

At both inclusions the equations are judgmental. On a seam `seam_rule` gives propositional computation. To recover a cocone after extension, the functions already agree by conversion. Function extensionality on `seam_rule` identifies their families of gluing paths. In the other direction we must prove equality of maps defined on all of `Z`. Function extensionality reduces this to a homotopy, and the *dependent* eliminator proves it. Its seam case is a lifted equality between functions. `lift_eq_maps_equiv` turns the lift into an equality of path composites. Substituting `seam_rule` leaves an inverse pair and a unit. `simplify_concat` removes both. This proves the universal property with no truncation hypothesis on $Y$.

### Naturality

Given $x\xrightarrow p y\xrightarrow q z$ and $h:f\sim g$, the common horizontal side `h y` lets us paste the naturality squares at `p` and `q` vertically. The new left side is `ap f p · ap f q`. The naturality statement for the composite wants `ap f (p · q)` instead. The inverse of `ap_concat f p q` is precisely the edge substitution in that direction. Do the same on the right.

```rocq
Module Naturality.
Section Composite.
  Context {A B : Type} {f g : A → B} (h : f ∼ g)
          {x y z : A} (p : x = y) (q : y = z).
  Definition stacked :=
    EqualitySquare.paste_vertical (EqualitySquare.naturality h p) (EqualitySquare.naturality h q).
  Definition composite : EqualitySquare (h x) (ap f (p · q)%_eq) (ap g (p · q)%_eq) (h z) :=
    EqualitySquare.change_edges (refl (h x)) (ap_concat f p q)⁻¹%_eq
      (ap_concat g p q)⁻¹%_eq (refl (h z)) stacked.
  Definition commutes :
    (h x · ap g (p · q)%_eq)%_eq = (ap f (p · q)%_eq · h z)%_eq :=
    EqualitySquare.boundary composite.
  Definition rebuilt := EqualitySquare.of_boundary commutes.
  Example same_filling : rebuilt = composite := Equiv.counit EqualitySquare.of_boundary composite.
End Composite.

Definition paste_agrees {A B : Type} {f g : A → B} (h : f ∼ g)
  {x y z : A} (p : x = y) (q : y = z) :
  composite h p q = EqualitySquare.naturality h (p · q)%_eq.
Proof.
  revert z q. elim p using eq_rect. intros a z q.
  elim q using eq_rect. intro b.
  change (EqualitySquare.paste_vertical (EqualitySquare.vertical_id (h b)) (EqualitySquare.vertical_id (h b)) =
          EqualitySquare.vertical_id (h b)).
  generalize (h b). generalize (g b). intros c r.
  elim r using eq_rect. intro d. exact (refl (@refl_sq B d)).
Defined.

Section OnASquare.
  Context {A B : Type} (f g : A → B) (h : f ∼ g)
          {a b c d : A} {t : a = b} {l : a = c} {r : b = d} {s : c = d}.
  Definition twice_transposed (cell : EqualitySquare t l r s) :
    EqualitySquare.transpose (EqualitySquare.transpose cell) = cell.
  Proof. elim cell using (@EqualitySquare_rect A). intro o. exact (refl (@refl_sq A o)). Defined.
  Definition across (cell : EqualitySquare t l r s) :
    EqualityCube (EqualitySquare.map f cell) (EqualitySquare.map g cell)
      (EqualitySquare.naturality h l) (EqualitySquare.naturality h r)
      (EqualitySquare.naturality h t) (EqualitySquare.naturality h s) := EqualityCube.naturality f g h cell.
End OnASquare.
End Naturality.
```

`commutes` is the resulting equality of composites. `rebuilt` reads it back as a square. The counit for `EqualitySquare.of_boundary` says that this recovers the particular square we started with, including its filling. The theorem `paste_agrees` shows that the pasted square equals the naturality square of the composite path. After induction on the two paths, both sides involve the same component `h b`. Generalizing its target and the component before path induction reduces the comparison to the reflexive square. In `twice_transposed`, eliminating a square reduces all four edges at once to reflexivity at an arbitrary vertex. In `across`, the two images of one square form opposite faces of a cube. The naturality squares on its four edges form the other four faces. This states compatibility one dimension higher and preserves which boundary goes with which face.

### Transfer

Consider increment on residue classes modulo two. A bit represents a class. Rewriting the type of increment along that identification gives a function on bits. Its input is decoded and its output encoded. Both maps come from the same equivalence.

```rocq
Module ChangeRepresentation.
Univalence Definition bit_path : ModTwo.Q = Two.
Proof. ua. exact ResidueAlgebra.classification. Defined.
Example uses_classifier : bit_path = ua bit_path_equiv := refl _.

Definition increment (x : ModTwo.Q) := ModTwo.plus x (ModTwo.class_of ModTwo.one).
Definition bit_increment : Two → Two.
Proof.
  pose (op := increment).
  rewrite bit_path in op. exact op.
Defined.
Example lookup (b : Two) :
  bit_increment b = ModTwo.read_bit (increment (ModTwo.class_of (ResidueAlgebra.pick b))) :=
  refl _.
Example zero_goes_to_one : bit_increment Two.zero = Two.one := refl _.
Example one_goes_to_zero : bit_increment Two.one = Two.zero := refl _.

Definition transfer_input {A B C : Type} (e : A ≃ B) (f : A → C) : B → C.
Proof. rewrite (ua e) in f. exact f. Defined.
Example input_rule {A B C : Type} (e : A ≃ B) (f : A → C) :
  transfer_input e f = (λ b ↦ f (Equiv.inverse e b)) := refl _.
End ChangeRepresentation.
```

`Univalence Definition bit_path` saves a type equality with a registered computational companion `bit_path_equiv`. `ua.` reduces the proof obligation to the desired equivalence. `rewrite bit_path in op.` gives `op` the type `Two → Two` and realizes the substitution by conjugation. In `lookup`, the forward map of the classifier acts on the result and its inverse on the argument. Both concrete bit values reduce by `refl`. `transfer_input` illustrates the contravariant input alone with a completely variable equivalence.

Use `rewrite p` for substitution in a goal and `rewrite p in H` in a hypothesis. For `p := ua e`, rewriting an endomorphism computes to conjugation. For a residue ring the equality `residue_eq_fin m nz` identifies its carrier with the finite index type. The equivalence `residue_fin_equiv m nz` still gives the actual remainder and representative maps. Preservation of ring operations under reduction is a separate theorem, `residue_reduction_hom`. [Substitution examples](../Tests/Integration/SyntheticRewrite.v) · [Modular applications](../Tests/Integration/ModularTransfer.v)

A variable equality supports the same syntax by ordinary transport. An opaque equality can also have a known computational interpretation. In `certified`, the comparison `k : p = ua e` tells Trocq exactly which maps realize substitution. A theorem can also transfer along a relation carrying just the required direction of implication.

```rocq
Module TransferChoices.
Definition named_path {A B : Type} (e : A ≃ B) : A = B := ua e.
Trocq Derive Equiv named_path.
Check named_path_equiv.

Definition certified {A B : Type} (p : A = B) (e : A ≃ B) (k : p = ua e) (a : A) : B.
Proof. trocq_path p using e by k in a as b. exact b. Defined.
Definition forward_graph {A B : Type} (e : A ≃ B) (a : A) : B.
Proof. trocq_relation (equiv_to_param e) in a as b. exact b. Defined.

Section ChangeGoal.
  Context (A B : Type) (back : B → A).
  Local Definition via_B := mkParam01 back.
  Trocq RelatedWith via_B via_B.
  Definition solve_through (b : B) : A.
  Proof. trocq to B with via_B. exact b. Defined.
  Example target_proof (b : B) : solve_through b = back b := refl _.
  Fail Trocq Use via_B.
  Local Definition default_back := mkParam01 back.
  Trocq Use default_back.
  Trocq Print Translations A.
  Definition inferred (b : B) : A.
  Proof. trocq. exact b. Defined.
End ChangeGoal.
End TransferChoices.
```

Use `trocq_path p using e` with optional `by k` and optional `in H as K`. A certificate identifies `p` with `ua e` or with its inverse, according to orientation. A freshly named `K` preserves the original hypothesis. `trocq_relation r in H as K.` takes a graph directly. When representations are ambiguous, orient the path explicitly and supply the equivalence. A path or a relation can only transfer what its available forward or backward structure supports.

In `ChangeGoal`, `mkParam01 back` is sufficient because proving `A` from `B` uses only the backward map. `Trocq RelatedWith via_B via_B.` registers a labelled choice, and `trocq to B with via_B` selects both the target and label. `Trocq Use default_back.` adds a default rule. `Trocq Print Translations A.` displays what the translator can use for `A`. The public foundation supplies the Ltac2 forms of `trocq`, including `to` and `with`. In the event of a registration conflict, see [Limits](#limits). For translation through a new datatype or a statement with dependent parameters, the [Trocq tutorial](trocq-tutorial.md) gives compiling examples of datatype derivation, labelled registrations, variance, and computation on constructors.

For example, to transfer through a packet that wraps one element, derive the polymorphic relation for the inductive and register its full lifting. `Packet_R` relates two packets by a supplied relation on their contents. `Packet_rel44` lifts the full relation structure needed for transfer in both directions. The final example selects a target using the same foundational import.

```rocq
Module TransferTools.
Inductive Packet@{u} (A : Type@{u}) : Type@{u} := packet (value : A).
#[only(trocq_poly)] Elpi derive Packet.
Check Packet_R.
Check Packet_rel44.
Trocq Use Packet_rel44.
Trocq Usage.

Section Backwards.
  Context (A B : Type) (back : B → A).
  Local Definition backward_graph := mkParam01 back.
  Trocq Use backward_graph.
  Definition with_target (b : B) : A.
  Proof. trocq to B. exact b. Defined.
End Backwards.
End TransferTools.
```

## Limits

The tested mathematical interfaces can be used directly for set quotients, dependent binary descent, one-dimensional graph presentations, the standard HITs, and cubical equality algebra. The following boundaries affect the way one writes a client.

| Situation | Current behavior and practical consequence |
| --- | --- |
| `elim z.` on a graph after reopening `NaturalNumber` | Reopening this earlier stage selects ordinary elimination. Use the named `FreeEqGrpd_rect`, or reopen `HoTTM.Foundation.FreeEqGrpd` for graph-aware `elim`. The public `Foundation` import selects graph elimination. |
| Selecting part of a dependent expression | The selected occurrences must abstract to a well-typed motive. Rewriting a hypothesis reindexes the later data that depend on it. |
| Substitution at an opaque type identification | Ordinary transport is available. For computation use a comparison with the univalent image of a chosen equivalence, as in `TransferChoices.certified`. |
| Registering the *same* Trocq witness in the labelled and default databases | In `TransferChoices` the second registration attempts to create an existing weakened witness. Use the labelled option directly or give the default witness its own local name as shown. |
| A warning about the `only` attribute during polymorphic datatype derivation | In this Rocq/Elpi combination, the packet example emits a warning and still generates `Packet_R` and `Packet_rel44`. Check the generated declarations before registering the lifting. |
| Namespaced structures inside a Rocq `Section` | `Prod Inductive` creates a module and is rejected there. Put the parameters on the declaration at module level, or declare an ordinary single-constructor inductive and run `Derive Predicates` inside the section. |
| Non-product structures | The generator expects a single nonrecursive, unindexed inductive with one constructor, unrestricted elimination and at least one named field. Mutual blocks, anonymous or let-bound fields, and template-polymorphic inductives are outside this interface. |
| Recursively generated points, faces between generating paths, or an indexed family of new carriers | The HIT command does not implement these signatures. A parameter may itself be a dependent family already in scope. A dependent motive for an existing HIT is also supported. |
| Coherence for general categories | `Category`, `Groupoid`, functors and natural transformations allow arbitrary hom-types. Cube subdivision and the iso-comma constructions carry their stated coherence hypotheses. [Categorical results and open questions](categorical-equality.md) |
| A reductive computation rule for every generator or for univalence | Use named edge beta theorems, `ua_counit`, and the supplied equivalences. A symbolic proof of agreement need not reduce to reflexivity. |

The short negative declarations below can be replayed together. `Fail` asserts that the enclosed command is rejected. The successful `Plain` declaration in the same section exhibits the available structure workflow. The rejected HITs test recursive points and a proposed face between parallel paths separately.

```rocq
Module Boundaries.
Section DeclaringInsideASection.
  Context (A : Type).
  Fail Prod Inductive Pointed := { point : A }.
  Inductive Plain : Type := mkPlain (point : A).
  Derive Predicates Plain.
  Check point_pred.
End DeclaringInsideASection.

Fail Higher Inductive RecursiveTree := {
  { fork : RecursiveTree → RecursiveTree };
  twist : ∏ t : RecursiveTree, fork t = fork t :> RecursiveTree;
}.
Fail Higher Inductive Filled := {
  { vertex : Filled };
  edge : vertex = vertex :> Filled;
  face : edge = edge;
}.
End Boundaries.
```

## Reference

### Mathematical library

Use `From HoTTM.Mathematics Require Import SmallTypes.` for small representatives and local smallness. The mathematical library also contains dependent sums and products, univalent families, equivalence identities, decidability and colimit descent. Each subject imports its mathematical prerequisites. [Module guide and computation laws](native-mathematics.md)

### Foundational order

Each foundational file exports its predecessor. The ordered table lists the mathematics and the first stage for each infrastructure command. [Foundational dependency order](../Foundation/Dependencies.md)

### Imports by purpose

Use `From HoTTM Require Import Foundation.` for ordinary mathematics. The [foundational dependency table](../Foundation/Dependencies.md) identifies where a construction or tactic first appears. Further imports can name individual mathematical subjects, including the experimental `HoTTM.Mathematics.GeneralTopology`. The experiments in integer factorization and in finite groups and residue rings live in `FundamentalTheoremOfArithmetic.v` and `FermatLittleTheorem.v`.

Binary and unary natural literals share the registered unsigned digit representations. The binary reader accumulates decimal or hexadecimal digits directly in binary. Its printer recovers decimal digits by doubling and adding the next bit. These computation rules are available after `BasicTypes`, before equality or univalence. The arithmetic experiment later identifies an eight-bit word with an element of `Fin 256` by univalence. [Dependency inventory](external-dependencies.md) · [Word enumerations](native-mathematics.md)

The two digit modules in `RocqNumberBridge` share names such as `digit_count`. Use `RocqNumberBridge.DecimalDigits.digit_count` and `RocqNumberBridge.HexadecimalDigits.digit_count` to distinguish them. The circle’s point and loop are `Circle.base` and `Circle.loop`. [Numeral syntax](../Infra/RocqNumberBridge.v) · [Standard higher inductive interface](../Foundation/BasicHigherInductiveTypes.v)

### Notation at the desk

| Read or write | Meaning or scope |
| --- | --- |
| `∏ x : A, B x`, `A → B`, `λ x ↦ t`, `id A`, `(g ∘ f)%_function` | Dependent product, function, abstraction, identity and composition. `function_scope` also contains `f ∼ g`. |
| `∑ x : A, B x`, `∃ x, B x`, `A × B`, `(a,b)`, `s.1`, `s.2` | HoTTM dependent sum, witness-carrying existential, product, pairing and projections. The constructors and type expressions use `type_scope`, projections use `core_scope`. |
| `A + B`, `Sum.inl a`, `Sum.inr b`, `A ↔ B` | Sum and its alternatives. `↔` is a pair of implications. `A ≃ B` includes inverse laws and coherence. |
| `0%type`, `1%type`, `2%type`, `ℕ` | Empty type, unit type, two-element type and unary naturals. `Two.zero` and `Two.one` are inhabitants. `3%nat` uses unary numeral syntax, `10%binNat` the binary datatype. Use `(n + m)%nat` or `nat_add n m` for unary addition. |
| `¬ A`, `(n ≤ m)%nat`, `(n ≤ m)%nat_compare`, `0xA%hexnat` | Negation maps into the empty type. The natural-number scopes give different comparisons. The first ≤ is a witness of an additive difference and the second is a strict comparison or equality. The hexadecimal scope reads unary naturals with the numeral import. |
| `x = y :> A`, `refl x`, `(p · q)%_eq`, `p⁻¹%_eq` | HoTTM equality with an explicit carrier, reflexivity, path composition and inverse. `eq_scope` also contains whiskering `·ₗ`, `·ᵣ` and horizontal composition `·₂` of 2-paths. |
| `(d ∘ e)%_equiv`, `e⁻¹%_equiv`, `h⁻¹%_hmtp` | Equivalence composition and inverse, and pointwise inverse of a homotopy. The operation selected by notation depends on the scope. |
| `EqualitySquare t l r b`, `DependentEqualitySquare B s`, `EqualityCube l r t b f k` | Explicit square and cube interfaces. `square_scope` is bound to `EqualitySquare`. Use named operations for pasting and boundary changes. |
| `merely A`, `exists_merely P`, `rel_comp R S` | A bundled mere proposition, hidden existential witness, and relational composition using a hidden intermediate object. |

### Commands and eliminators

| When the goal is… | Reach for… |
| --- | --- |
| A section over `x = y` | `elim p using eq_rect.`, `eq_dom_rect`, `eq_cod_based_rect`. Preview a motive with `eq_elim? p.` |
| A path of functions or pairs | `rewrite <- (funext f g).`, `happly`, `Sig.eq_of_lift p q` or `sigma_eq_equiv` |
| A construction over an equivalent carrier | `rewrite (ua e) in H.`, `e a`, `Equiv.inverse e b`, `equiv_rect e P d`, `transport P (ua e)` |
| A parameterized structure and its fields | `Prod Inductive`, `S.f`, nonfinal `S.f_pred`, terminal `S.pred`, `S.S_rect`. Request uniform families with `Derive Completions S.S.` or `Derive Admissibilities S.S.` |
| A HIT map or section | `Higher Inductive?` to inspect, `Higher Inductive` to declare. `H_rec` for a map, `H_rect` or `H_ind` for a section. `H_rec_beta_edge` or `H_rect_beta_edge` for the edge named `edge` |
| A map out of a graph or sequential colimit | `FreeEqGrpd_rec`, `FreeEqGrpd_rect`, `FreeEqGrpdRel_rect`. For a sequence use `TypeSequence.incl`, `TypeSequence.cocone`, `TypeSequence.rect` and `TypeSequence.rect_beta_cocone`. [Sequential colimits](../Foundation/TypeSequence.v) |
| A map from classes to a set | `SetQuotient R`, `quot a`, `Quotient.cocone r`, `Quotient.rec R B hB f respect`, `Quotient.maps_equiv` |
| A section or a proof on classes | `Quotient.rect` for a family of sets. `quotient_ind_prop`, `quotient_ind_prop2`, `quotient_ind_prop3` for families of propositions |
| A binary map from classes | `quotient_descend2` for a fixed target set. `quotient_binary_operation` for an internal operation. `Quotient.rect2` for a family of sets |
| Information about representatives from class equality | `quotient_effective R e a b` or `quotient_eq_equiv R e a b` |
| A commuting or pasted diagram | `EqualitySquare.of_boundary`, `EqualitySquare.boundary`, `EqualitySquare.change_edges`, `EqualitySquare.paste_horizontal`, `EqualitySquare.paste_vertical`, `EqualitySquare.naturality`, `EqualityCube.naturality` |
| A shorter tactic proof | [Proofs](#proofs) gives the syntax, proof-state changes and examples of `refl`, `lhs`, `rhs`, `inverse`, `construct`, `pathelim`, `sig_eq_elim`, `contradiction`, `cancel_concat` and `simplify_concat`. |
| A transfer under binders or through an operation | [Transfer](#transfer) gives `Univalence Definition`, `Trocq Derive Equiv`, `trocq_path`, `trocq_relation`, `Trocq Use`, `Trocq RelatedWith`, `Trocq Print Translations` and `trocq to` with a label. `Trocq Usage.` prints the backend command forms. |

A useful final check after developing new mathematics is to inspect both its public type and its assumptions. For this companion, Rocq reports that `ModTwo.bit_set` and `Naturality.commutes` are closed under the global context. `ResidueAlgebra.classification` uses `ua`, `ua_counit` and the primitive graph path `FreeEqGrpd.mor`. `PushoutMaps.mapping_out` also uses the graph's dependent edge computation rule `FreeEqGrpd_compt1`. These checks explain which foundational results the examples actually use. [Executable companion](examples/Manual.v)

```rocq
Module DeskChecks.
Check (3%nat : ℕ).
Check (10%binNat : BinNat).
Check (0xA%hexnat : ℕ).
Check (λ n m : ℕ ↦ (n ≤ m)%nat).
Check (λ n m : ℕ ↦ (n ≤ m)%nat_compare).
Check (λ (A B C : Type) (e : A ≃ B) (d : B ≃ C) ↦ (d ∘ e)%_equiv).
Check @eq_dom_rect.
Check @eq_cod_based_rect.
Check @Quotient.rect_beta_cocone.
Check @Quotient.maps_equiv.
Check @quotient_ind_prop2.
Check @quotient_map_compose.
Check @EqualitySquare.boundary_transpose.
Check @EqualityCube.fill_front.
Check @DependentEqualityCube.
Print Assumptions ModTwo.bit_set.
Print Assumptions ResidueAlgebra.classification.
Print Assumptions PushoutMaps.mapping_out.
Print Assumptions Naturality.commutes.
Print Assumptions ChangeRepresentation.zero_goes_to_one.
End DeskChecks.
```

## Mathematical reading notes

These examples relate the terminology to specific constructions, universal properties and models.

### Further constructions in HoTTM

| Conventional concept | Categorical or ordinary mathematical interpretation | HoTTM terminology, notation and declarations |
| --- | --- | --- |
| Reindexing a family | Restricting a family along a base map. Its total object is a pullback over that map. | `P ∘ f`, `reindex_sections` |
| Fiber of a function | The inverse image of a point with a specified equality to that point. | `Fiber.Fiber f y`, `total_fibers` |
| Contractible type | An object with a center and an equality from it to every point. It is equivalent to the one-point object. | `is_contractible`, `ContractibleType` |
| Mere proposition and set | In a proposition any two elements are equal. In a set every equality type is a proposition. | `is_prop`, `HProp`, `is_set` |
| Predicate, subset and existence | A proposition-valued fiber expresses membership. Its total object is a subtype. Truncating a dependent sum expresses mere existence of a witness. | `Subset X`, `∑ x, P x`, `merely` |
| Enumeration and mere finiteness | An enumeration labels the elements by a finite ordinal. Its mere existence suffices to determine a cardinal number. | `Enumeration`, `Finite`, `cardinal` |
| Equality elimination or path induction | To construct a dependent result about an arbitrary equality, give its value at the identity with the indicated endpoints allowed to vary. | `eq_rect`, `eq_dom_rect`, `eq_cod_rect` |
| Equality of dependent pairs | A base equality together with a lift connects two points of a total object. | `Sig.eq_of_lift`, `sigma_eq_equiv`, `sigma_eq_type` |
| Function extensionality | Equality of functions is characterized by pointwise equality. The correspondence also applies to sections. | `happly`, `funext_equiv`, `funext` |
| Equivalence of types | A reversible correspondence, with inverse maps and coherent inverse laws. Between sets this expresses a bijection. | `e : A ≃ B`, `e a`, `Equiv.inverse e b` |
| Identity of structures | Identifying carriers and the structure transported along that identification gives equality of structured objects. For types with a fixed truncation bound, a carrier equivalence suffices. | `TruncatedType`, `trunc_type_univalence`, `trunc_eq_carrier` |
| Higher inductive type | An object generated by elements and specified equalities, with an elimination rule respecting both. | `Circle`, `base`, `loop`, `Suspension`, `merid` |
| Cone and limit | Legs from a common source form a cone with their compatibilities. Maps **into** a limit correspond to cones from the source. | Pullback example `Cones.pullback`, `Cones.mapping_in` |
| Cocone and colimit | Legs to a common target form a cocone with their compatibilities. Maps **out of** a colimit correspond to cocones with that target. | `TypeSequence.colimit`, `SequentialColimits.maps_equiv` |
| Homotopy coequalizer | A parallel pair is coequalized by a map equipped with an equality of its composites on each input. | `Coequalizer.incl`, `Coequalizer.cocone`, `Coequalizers.maps_equiv` |
| Homotopy pushout | A span has two legs to its pushout and a specified agreement on their common source. This data universally describes maps out. | `Pushout.inl`, `Pushout.inr`, `Pushout.cocone`, `Pushouts.maps_equiv` |
| Set quotient by a relation | Its classes represent points modulo the generated identifications. Its mapping property ranges over sets. | `SetQuotient`, `quot`, `Quotient.cocone`, `Quotient.maps_equiv` |
| Descent of a family | Compatible fibers over the generators define a family on a realization. Transport recovers the prescribed action. | `GraphDescent`, `realize_family`, `transport_edge` |
| Product topology | The coordinate projections test continuity of a map into the indexed product. | `product_topology`, `product_universal` |
| Transfer of a theorem | Substitution carries a theorem across an equality. A suitable relation may also transfer a statement in a specified direction. | `rewrite`, `transport`, `trocq_relation` |

The examples below give the hypotheses and the direction of the relevant maps. The source index at the end also supports lookup from a declaration name.

### Objects, families and sections

A closed term $a:A$ is simply an element. A function between types preserves equality. A morphism between groups or between topological spaces has further conditions coming from the structure on its source and target. In a categorical model with terminal object $1$, its interpretation is a map $1\to A$. A term depending on $x:X$ with a fixed target $A$ is interpreted by a map $X\to A$. If the target also depends on $x$, the corresponding map goes from $X$ to the total object of the family and projects back to the identity on $X$. This last triangle is what it means to be a **section**. These are interpretations of judgments in context. Internally, the element, function or section can be used directly. A topological interpretation requires a model, and an ordinary topological space developed within HoTTM has a carrier and a specified family of opens. [HoTT Book, §§1.1–1.6](https://homotopytypetheory.org/book/) · [Topological spaces](../Mathematics/Topology/Spaces.v)

For example, take the family whose fiber at a natural number $n$ consists of the positions in a list of length $n$. Its dependent sum consists of pairs $(n,i)$ with $i$ a position at length $n$. Its dependent product would choose a position for **every** length. There is no such section because the fiber at zero is empty. Restricting the family to positive lengths gives a section by choosing the first position. This example uses the finite types and their first-position constructor. [Natural and finite types](../Foundation/BasicTypes.v)

In general, the projection $\sum_{x:A}P(x)\to A$ forgets the fiber coordinate. Its fiber over $a$ is **equivalent** to $P(a)$. Conversely, the total object of the fibers of a map $f:E\to A$ is equivalent to $E$. A point of the fiber over $a$ supplies both $e:E$ and an equality $f(e)=a$. At appropriate universes HoTTM proves an equivalence between families on a base and bundles over it. For a map $g:B\to A$, reindexing gives the family $P(g(b))$ on $B$. In the slice categories of a locally cartesian closed model, dependent sum and dependent product along $g$ are the left and right adjoints of this reindexing. This describes the family operations in such a model. Interpreting the higher identity types of HoTT requires additional structure. [Fibers and total objects](../Mathematics/DependentSums.v) · [Families and bundles](../Mathematics/FamiliesAndBundles.v) · [Sections](../Mathematics/FunctionSpaces.v) · [Xu Huang, *Locally Cartesian Closed Categories*](https://arxiv.org/abs/2202.04543)

For a constant family, the dependent sum is a binary product and the dependent product is a function type. The product projections characterize maps **into** the product. The coproduct injections characterize maps **out of** the coproduct. In the language of mapping types these are natural equivalences $(T\to A\times B)\simeq(T\to A)\times(T\to B)$ and $(A+B\to T)\simeq(A\to T)\times(B\to T)$. The empty coproduct is initial and the empty product terminal. The uniqueness assertions are contractibility of the corresponding mapping types. [Basic types and notation](../Foundation/BasicTypes.v) · [Products](../Mathematics/Products.v) · [HoTT Book, §§1.5, 1.7, 2.6 and 2.15](https://homotopytypetheory.org/book/)

The difference between data and a property also appears in ordinary mathematics. An element of a subtype is a point with evidence of membership. In a direct image, membership records mere existence of such a preimage. Similarly, an enumeration of a finite type supplies both a length and a labeling by that many positions. Its propositional truncation says that an enumeration exists. The development of Fermat’s theorem extracts a cardinal number using uniqueness of the length. [Subsets and their images](../Mathematics/Subsets.v) · [Propositions](../Foundation/Logic.v) · [is_finite cardinality](../FermatLittleTheorem.v)

### Generators, induction and computation

Zero and successor generate the natural numbers. Given a set $B$, a point $b:B$ and an endomap $s:B\to B$, recursion gives the unique function carrying zero to $b$ and successor to $s$. This is initiality for the functor $X\mapsto 1+X$ on sets. For type-valued targets the corresponding homotopy-initial formulation asks for contractibility of the type of algebra maps, including their compatibility data. For a family $P(n)$, induction instead takes a point of $P(0)$ and a step $P(n)\to P(n+1)$ and constructs a section. A recursor gives the extension. Its computation rules describe the extension on the generators. A universal-property theorem also proves uniqueness in the appropriate sense. [Natural-number foundation](../Foundation/BasicTypes.v) · [HoTT Book, §§5.1–5.4](https://homotopytypetheory.org/book/) · [Sojakova on homotopy-initial algebras](https://arxiv.org/abs/1402.0761)

Higher inductive presentations may also specify generating equalities. For the circle, the data for a map out are a point of the target and a self-equality at that point. The suspension of $A$ requires two points and an equality between them for each $a:A$. Equivalently one can view the latter data as a cocone on the span $1\leftarrow A\to1$. HoTTM keeps the customary name *meridian* in this two-pole presentation. In graph-based eliminators the point rule holds by reduction and the equality rule is supplied by a theorem. Both express how the extension respects its generators. [Circle and suspension](../Foundation/BasicHigherInductiveTypes.v) · [Suspension mapping property](../Mathematics/Spheres.v) · [Induction and computation](higher-inductives.md)

### Elementary equality

An equality $p:x=y$ can itself be the endpoint of another equality. Identity, inverse and composition obey the groupoid laws, with associativity and the unit and inverse laws witnessed by equalities. This is the internal *equality groupoid*, with potentially higher coherence. A geometric path is an interpretation in a suitable model. An isomorphism between objects of an ordinary category, by itself, gives no general rule for substitution in a dependent type. [Equality algebra](../Foundation/Equality.v) · [HoTT Book, §§2.1–2.3](https://homotopytypetheory.org/book/)

Equality elimination (often called *J* or *path induction*) constructs a dependent result from its value at reflexivity. The two based forms hold the source or the target fixed while the opposite endpoint varies. HoTTM allows independent carrier and motive universes for both. Substitution along a map reindexes a whole family. Transport along $p:x=y$ sends one value of $P(x)$ into $P(y)$. Applying a map $f$ to $p$ gives an equality $f(x)=f(y)$ and respects equality identities and composition. Applying a dependent section gives a lift. Each action at reflexivity can be read from its computation rule. [Equality elimination](equality-elimination.md) · [Transport](../Mathematics/Transport.v)

### Dependent and higher equalities

Fix $p:x=y$, $u:P(x)$ and $v:P(y)$. A **lift over** $p$ means that transporting $u$ along this particular $p$ gives $v$. This is the definition of `Sig.lift P p u v`, also called a *dependent path* or *pathover*. Equality between the total points $(x,u)$ and $(y,v)$ allows the base equality to vary. HoTTM first proves an equivalence between this total equality type and the sum over $p:x=y$ of its lifts. Univalence then identifies those **two types**. A section supplies such a lift for each base equality by its dependent action. [Lifts](../Foundation/DependentEquality.v) · [The equivalence and identification](../Foundation/Equivalence.v)

A square with four specified equality edges has a type of fillers. Taking its boundary gives an equality between the two routes around it. HoTTM proves this operation inverse to filling from such an equality. This comparison is an equivalence. A cube specifies six compatible squares and asks for a higher filler. A dependent square or cube lies over a specified base square or cube. For a commutative square of ordinary functions, composition takes place between functions, and pointwise commutation is a different statement with its own domain and codomain. [Equality squares](../Foundation/EqualitySquare.v) · [Equality cubes](../Foundation/EqualityCube.v)

### Graphs and realizations

A directed graph supplies objects, arrows, a domain and a codomain. To map its realization into $B$, give an image of each object and an equality from the image of each arrow's domain to the image of its codomain. This mapping property describes the homotopy coequalizer of the domain and codomain maps. The graph can also be presented by a family of arrow witnesses indexed by pairs of objects. Realizing with a relation as input is the interface `FreeEqGrpdRel`. The terms *graph quotient* and *typal quotient* occur for this unrestricted construction. Each realized arrow has an inverse as an equality, and the realization retains higher equality information. An ordinary free groupoid has sets of arrows between its objects. [Indexed and total graphs](../Foundation/Graphs.v) · [Graph realization](../Foundation/FreeEqGrpd.v) · [Graph presentations](higher-inductives.md#graphs-and-their-realizations) · [Kraus and von Raumer, §1.2](https://arxiv.org/abs/1901.06022)

An existing category already specifies identities and composites. Its groupoid completion inverts all arrows while respecting those laws. More generally, a localization has a mapping property for functors that invert specified arrows. Realizing just the underlying graph supplies no generating relations for an existing composition law. A *nerve* records composable strings with face and degeneracy maps. In a simplicial triangle the 1-skeleton contains all three edges. The spine consists of the two consecutive edges and their vertices and degeneracies. A *skeleton of a category* instead chooses a representative of each isomorphism class and the full subcategory on those representatives. Each of these constructions uses different data. [Lurie, *Higher Topos Theory*, §§1.1.2, 1.2.5 and 2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf)

### Colimits, limits and quotients

A cone from $T$ gives maps from $T$ to the diagram objects that fit together along its arrows. A limit represents this assignment. Giving a map $T\to L$ amounts to giving such a cone. For a cospan $A\to C\leftarrow B$, a point of the pullback consists of $a:A$, $b:B$ and an equality of their images in $C$. Thus a cone from $T$ supplies two maps and a chosen equality at every input. For an indexed product the legs are the projections. In ordinary topology a map into a product is continuous precisely when its composites with all projections are continuous. [Mac Lane on universal constructions](https://doi.org/10.1007/978-1-4757-4721-8) · [Checked pullback example](#categories) · [Indexed product topology](../Mathematics/Topology/Maps.v) · [Binary product topology](../Mathematics/Topology/Products.v)

Dually, a cocone has legs **to** a common target. A colimit represents cocones by maps **from** it. For $X_0\xrightarrow{f_0}X_1\xrightarrow{f_1}\cdots$, the complete cocone with fixed target $B$ consists of stage maps $k_n:X_n\to B$ and chosen equalities $d_{n,x}:k_n(x)=k_{n+1}(f_n(x))$. In a higher setting more general indexing diagrams can require further coherence. For this sequence the indicated data suffice. Write $L$ for its colimit. The distinction between one component and the full cocone is visible in the maps of the universal property.

| Datum | For the sequence |
| --- | --- |
| Canonical legs | $i_n:X_n\to L$, given by `TypeSequence.incl`. |
| Compatibility at a transition | $e_{n,x}:i_n(x)=i_{n+1}(f_n(x))$, given by `TypeSequence.cocone n x`. |
| Complete canonical cocone | The pair $(i,e)$ with vertex $L$. |
| Restriction and extension | $h:L\to B$ restricts to $(h\circ i_n,\operatorname{ap}_h(e_{n,x}))$. Conversely, recursion extends $(k,d)$ to $L\to B$. |

HoTTM proves that extension and restriction are inverse, including recovery of the chosen compatibilities. The value of an extension on a leg computes by reduction. Its action on a transition recovers $d_{n,x}$ by a propositional computation rule. Passing to a proposition-valued target makes the choice of compatibility immaterial. [Sequential construction](../Foundation/TypeSequence.v) · [Mapping equivalence](../Mathematics/SequentialColimits.v) · [Rijke, *Classifying Types*, Lemma 3.6.3](https://www.andrew.cmu.edu/user/awodey/students/RijkeThesis.pdf#page=82)

For a parallel pair $f,g:A\to B$, a cocone can be presented by a leg $k:B\to T$ and equalities $k(f(a))=k(g(a))$. For a span $A\leftarrow C\to B$, it consists of two legs with an agreement on $C$. In both cases the named constructor supplies the **compatibility** of the canonical legs. Restricting a map gives an entire target cocone. In the worked pushout example, the local notation `target_cocones` denotes the type of complete target cocones. A family used for descent can instead supply an equivalence on each overlap. Its image under univalence identifies the two fibers, and a section must agree under the supplied equivalence. [Coequalizer](../Mathematics/Coequalizers.v) · [Pushout](../Mathematics/Pushouts.v) · [Worked mapping property](#pushouts) · [Standard constructors](../Foundation/BasicHigherInductiveTypes.v)

A reflection has a specified class of targets. Precomposition with $A\to\lVert A\rVert$ gives an equivalence of mapping types for every proposition-valued target. The set reflection similarly permits every set as target. A set quotient first realizes the relation and then applies set reflection. Each relation witness gives an equality of classes. The graph with one vertex and one generating loop illustrates the effect. A map from its realization chooses a point and a self-equality. Once the target is a set there is a unique self-equality at that point. This accounts for the different information observed by the two mapping properties. [Propositional truncation](../Foundation/PropositionalTruncation.v) · [Set truncation](../Foundation/Truncation.v) · [Quotient mapping property](../Foundation/Quotient.v)

### Equality, equivalence and transfer

A homotopy gives an equality at each argument. Function extensionality makes pointwise equality and equality of functions equivalent, and univalence identifies those two witness types. Likewise, for types $A,B$ in a common universe, univalence says that reading an equality as an equivalence gives an equivalence $(A=B)\simeq(A\simeq B)$. Applying its inverse to a particular equivalence $e$ gives an equality $A=B$. This permits substitution of one type for the other in any dependent statement. Transport along this equality agrees propositionally with the forward map of $e$. Where a theorem describes a correspondence, as in mapping out of a colimit, its forward and inverse maps are themselves part of the result. [Homotopies](../Foundation/Homotopy.v) · [Function extensionality and univalence](../Foundation/Equivalence.v) · [Transport along univalence](../Mathematics/UnivalentFamilies.v)

Identifying structured objects also requires identifying the structure after transport. For types equipped with the same truncation bound, the witness of truncatedness is a proposition. HoTTM proves that equality of the bundled objects is equivalent to equivalence of their carriers. The carrier equality recovered from that identification is the univalent image of the supplied equivalence. [Identity of truncated types](../Mathematics/TruncatedTypes.v)

For additional structure, the law to check depends on the structure. For example, two topologies on a fixed carrier are equal when each open of either is open in the other. Comparing spaces on different carriers additionally involves the carrier correspondence. A homeomorphism identifies the types of open subsets because it and its inverse preserve openness. Similarly, rewriting a modular operation along `residue_eq_fin` computes with the residue classifier. An identification of rings would also have to account for their operations. For a weaker relation the available direction of transfer depends on the relation and how it occurs, including contravariant function arguments. [Topology and extensionality](../Mathematics/Topology/Spaces.v) · [Transfer tutorial](trocq-tutorial.md) · [Trocq bridge](../Infra/TrocqBridge.v)

### Declaration index

This supplementary index locates the mathematical discussion from a name in source or from a familiar HoTT spelling, including `paths` for identity and Coq-HoTT’s `DPath` for a dependent path.

| HoTTM name | Conventional lookup |
| --- | --- |
| `ap`, `apd`, `transport` | [Action on paths, dependent action, substitution](#elementary-equality) |
| `Coequalizer.incl`, `Coequalizer.cocone`, `Pushout.cocone` | [Coequalizer and homotopy pushout constructors](#colimits-limits-and-quotients) |
| `DependentEqualitySquare`, `DependentEqualityCube` | [Dependent path square and cube](#dependent-and-higher-equalities) |
| `eq`, `refl`, `Eq.concat`, `Eq.inv` | [Identity type, constant path, concatenation and reversal](#elementary-equality) |
| `eq_rect`, `eq_dom_rect`, `eq_cod_rect` | [Path induction and the two based forms](#elementary-equality) |
| `EqualitySquare`, `EqualityCube` | [Path square, cube and boundary](#dependent-and-higher-equalities) |
| `Equiv`, `idtoequiv`, `ua` | [Equivalence and univalence](#equality-equivalence-and-transfer) |
| `FreeEqGrpd`, `FreeEqGrpd.obj`, `FreeEqGrpd.mor`, `FreeEqGrpdRel` | [Graph quotient, point and path constructors](#graphs-and-realizations) |
| `funext`, `funext_equiv`, `happly` | [Function extensionality and homotopy](#equality-equivalence-and-transfer) |
| `PropTrunc`, `SetTrunc`, `SetQuotient`, `Quotient.cocone` | [Truncation and set quotient](#colimits-limits-and-quotients) |
| `TypeSequence.colimit`, `TypeSequence.incl`, `TypeSequence.cocone`, `SequentialColimits.maps_equiv` | [Sequential colimit, point constructor and glue](#colimits-limits-and-quotients) |
| `Sig.lift`, `sigma_eq_equiv`, `sigma_eq_type` | [Dependent path, identity of dependent pairs](#dependent-and-higher-equalities) |
| `rewrite`, `trocq_relation`, `trocq_path` | [Substitution and relational transfer](#equality-equivalence-and-transfer) |
| `Sig.Sig`, `Sum.Sum`, `One`, `Zero`, `family_bundle_equiv` | [Families, sums and sections](#objects-families-and-sections) |
| `Nat.Nat_rect`, `TypeSequence.rect`, `TypeSequence.rec` | [Induction, recursion and computation](#generators-induction-and-computation) |
