# Using Trocq in HoTTM proofs

A theorem identifying two mathematical representations can expose an equality for substitution and a registered equivalence for transfer. Check the relation selected for the mathematical statement, including contravariance in a function argument, and inspect assumptions and constructor computation when they matter to the application. [Equality and transfer](HoTTM-manual.md#equality-equivalence-and-transfer)

Use `trocq to T` when you know how to prove `T` and have a relation that can take its inhabitants back to your current goal. Start with a single map. The same tactic can later build that map for an entire statement, including its arrows, dependent binders, type universes and datatypes. The Rocq blocks below form one file in reading order. The last section gives the commands to compile and kernel-check it. The [developer reference](trocq-architecture.md) describes the underlying records and build.

## 1. Transfer one value

Load the tactic, HoTTM's mathematics and the usual mathematical registrations. HoTTM selects Ltac2 as its default proof mode. `ltac1:(...)` invokes the Ltac1 notation exported by Trocq.

```coq
From Trocq Require Import Trocq.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra.Trocq Require Import Bridge.
Set Universe Polymorphism.
```

If you already have a HoTTM path between types, pass it directly to `trocq_path`.

```coq
Example transfer_by_path (A B : Type) (p : A = B) : B → A.
Proof.
  intros b.
  trocq_path p.
  exact b.
Defined.
```

For a path variable `p : A = B`, a goal convertible to `A` becomes `B`. Trocq uses the backward map of `id_to_param p` to turn the eventual proof of `B` into a proof of `A`. Use `trocq_path (p⁻¹%_eq)` to go the other way.

To give a named equality a computational companion, open its proof with `Univalence Theorem` or `Univalence Definition`. The Ltac2 tactic `ua.` changes a type-equality goal to an equivalence goal. Close the proof with `Defined.` to publish both declarations.

```coq
Univalence Theorem representation_path {A B : Type} (e : A ≃ B) : A = B.
Proof. ua. exact e. Defined.

Example companion_body {A B : Type} (e : A ≃ B) :
  representation_path_equiv e = e := refl _.
Example companion_path {A B : Type} (e : A ≃ B) :
  representation_path e = ua (representation_path_equiv e) := refl _.

Definition read_representation {A B C : Type} (e : A ≃ B) (f : A → C) : B → C.
Proof. trocq_path (representation_path e) in f as g. exact g. Defined.
Example read_representation_computes {A B C : Type} (e : A ≃ B) (f : A → C) :
  read_representation e f = (fun b => f (eqvInv e b)) := refl _.
```

For an ordinary transparent theorem, run `Trocq Derive Equiv name.` after `Defined.` in the theorem’s module. Both interfaces extract the elaborated equivalence under the theorem’s parameters. The registered companion and its equality retain the same universe context. [Declaration command](../Infra/Trocq/plugin/ua_command.mlg)

For a registered equality, both `trocq_path p` and `trocq_path (p⁻¹%_eq)` match either endpoint. A whole endpoint takes priority over one inside a compound type. If both match equally well, select the direction explicitly with `trocq_path p using e` or `trocq_path (p⁻¹%_eq) using e`. The same forms accept `in H as H'`. A hypothesis transfer keeps `H` and applies the forward map of the oriented graph. A goal uses its backward map. Reversal uses `Param44_sym`, and the usual Trocq rules determine variance inside functions and dependent products. [Bidirectional examples](../Tests/Trocq/CompanionTransfer.v)

For a path without a registered companion, `trocq_path p in H as H'` uses the forward map of `id_to_param p`. This includes a bare `ua e`, whose computation can be blocked by axiomatic univalence. Supply `using e` to use the forward function explicitly.

```coq
Example compute_with_equivalence (A B : Type) (e : A ≃ B) (a : A) : B.
Proof.
  trocq_path (ua e) using e in a as b.
  exact b.
Defined.

Example compute_with_equivalence_beta (A B : Type) (e : A ≃ B) (a : A) :
  compute_with_equivalence A B e a = eqv e a := refl _.
```

`trocq_path ((ua e)⁻¹%_eq) using e in H as H'` selects the inverse function of `e`. With an opaque path `p`, write `trocq_path p using e by k in H as H'` where `k : p = ua e` or `k : p = (ua e)⁻¹%_eq`. The bridge checks this equality when choosing the graph. For a relation `r` supplied directly, use `trocq_relation r in H as H'`. Its forward map computes to `map r H` on a direct endpoint. [De Morgan and datatype conversion examples](../Tests/Trocq/ComputationalTransfer.v)

The same hypothesis forms lift the relation through compound types. For `H : A → C → A`, supplying `e : A ≃ B` gives `H' : B → C → B` computing to `fun b c => eqv e (H (eqvInv e b) c)`. A relation with only a forward map suffices in covariant positions. A domain can require a reverse map.

Fixed types such as `C` receive a local identity relation. For `D : C → Type` over a fixed index, congruence supplies the relation between its fibers. For a family over changing indices, register the fiberwise relation you want Trocq to use. Trocq uses its existing rules for dependent products, native paths and registered datatypes. [Structural transfer tests](../Tests/Trocq/ComputationalTransfer.v)

For a larger goal, the tactic can abstract occurrences of `A` and use Trocq's existing rules on the surrounding expression. The Elpi translator binds the source, target and witness in its variable environment for that call. Other parts of the expression use the usual registrations. The binding expires when the call returns. [De Morgan proof](../Foundation/Logic.v) · [Proof-local transfer tests](../Tests/Trocq/PathTactic.v)

Suppose the goal is `A`, you have `b : B`, and you know `back : B → A`. Give that fact a name as a Trocq relation.

```coq
Section FirstTransfer.
  Context (A B : Type) (back : B → A).
  Local Definition from_B : Param01.Rel A B := mkParam01 back.
  Trocq Use from_B.
  Trocq Print Translations A.

  Definition first_transfer (b : B) : A.
  Proof.
    ltac1:(trocq to B).
    exact b.
  Defined.

  Definition inferred_transfer (b : B) : A.
  Proof. ltac1:(trocq). exact b. Defined.

  Example first_computes (b : B) : first_transfer b = back b := refl _.
End FirstTransfer.
Print Assumptions first_transfer.
```

Read `Param01.Rel A B` from left to right. The first digit is the structure from `A` to `B`. The second digit is the structure from `B` to `A`. Here 0 requires no map and 1 provides a map. `Trocq Use from_B.` registers the named witness. `Trocq Print Translations A.` reports `B` with `lvl [] -> [01]`, meaning this rule requires no parameter relations and offers class 01.

At `trocq to B` the goal changes from `A` to `B`. The partial proof is `comap from_B (?b : B)`. Filling the hole with `b` gives a proof of `A`. The example `first_computes` checks by reflexivity that this computes to `back b`. The theorem is closed under the global context. With this single candidate, bare `trocq` also infers `B`. For this one step, `exact (back b)` is the shorter ordinary proof. [Related repository example](../vendor/trocq/tests/unit_to.v)

### Choosing between translations

When different targets are available, `trocq to B` names the one you want. To select a particular collection of rules, attach witnesses to a label with `Trocq RelatedWith` and use `with`. Here the first argument of each registration is its label and the second is the witness to attach. Using the witness name for both is convenient.

```coq
Section ChooseTranslation.
  Context (A B C : Type) (fromB : B → A) (fromC : C → A).
  Local Definition via_B := mkParam01 fromB.
  Local Definition via_C := mkParam01 fromC.
  Trocq RelatedWith via_B via_B.
  Trocq RelatedWith via_C via_C.

  Definition choose_C (c : C) : A.
  Proof. ltac1:(trocq with via_C). exact c. Defined.
End ChooseTranslation.
Print Assumptions choose_C.
```

`choose_C` uses `via_C` to generate the subgoal `C`. The combined notation is `trocq to C with via_C`. Labels are helpful when two collections of registrations describe different representations of the same source. [Labelled selection](../vendor/trocq/tests/unit_relatedWith.v)

## 2. Lift an equivalence through an arrow

A denial of `P + (P → 0)` is a single function. De Morgan gives a more convenient representation, a pair consisting of a refutation `n : P → 0` and a refutation of that refutation `nn : (P → 0) → 0`. The contradiction in the second representation is just `nn n`.

```coq
From HoTTM.Foundation Require Logic.

Section DeMorgan.
  Context (P : Type).
  Local Definition denied_choice := (P + (P → 0)) → 0.
  Local Definition two_refutations := (P → 0) × ((P → 0) → 0).
  Local Definition answer := Zero.

  Local Definition split_negation : Param44.Rel denied_choice two_refutations :=
    equiv_to_param (Logic.deMorgan_NegCoprod_equiv P (P → 0)).
  Local Definition same_answer : Param04.Rel answer answer :=
    Fun.toParamSym (id answer).
  Trocq Use split_negation same_answer.

  Definition refute_denial : denied_choice → answer.
  Proof.
    ltac1:(trocq to (two_refutations → answer)).
    exact (λ h ↦ h.2 h.1).
  Defined.
End DeMorgan.
Print Assumptions refute_denial.
```

`Logic.deMorgan_NegCoprod_equiv` supplies the equivalence. `equiv_to_param` turns it into a full graph relating the two named types. `same_answer` relates the common codomain to itself. Trocq selects **`Param01_arrow`**. To use the function on the right to prove the function on the left, it sends the input forward across the De Morgan graph and the output back across the identity. The pair projections in `h.2 h.1` are the whole target-side proof.

`Univalence Theorem lemEqDne : LEM = DNE` generates the companion `Logic.lemEqDne_equiv`. Its forward map `eqv Logic.lemEqDne_equiv` takes excluded middle to double-negation elimination. Its inverse `eqvInv Logic.lemEqDne_equiv` uses this De Morgan argument to recover excluded middle. [LEM and DNE development](../Foundation/Logic.v)

The full graph in the domain is compatible with the weak outer arrow rule. `equiv_to_param` itself is constructive. The particular equivalence supplied here uses derived function extensionality, so `Print Assumptions refute_denial.` lists `ua` and `ua_counit`. [Equivalence graph](../vendor/trocq/std/Common.v)

### Transfer a law about named operations

A carrier equivalence is enough to relate the carriers. When the statement also mentions operations, register the fact that they respect that relation. Here a theorem that every element of `B` is fixed by `g` gives the corresponding theorem about `f` on `A`.

```coq
Section Operations.
  Context (A B : Type) (e : A ≃ B).
  Local Definition graph_e : Param44.Rel A B := equiv_to_param e.
  Context (f : A → A) (g : B → B).
  Context (respects : ∏ (x : A) (y : B), graph_e x y → graph_e (f x) (g y)).
  Trocq Use graph_e respects.

  Definition copy_fixed_points (known : ∏ y : B, g y = y) : ∏ x : A, f x = x.
  Proof. ltac1:(trocq to (forall y : B, g y = y)). exact known. Defined.
End Operations.
Print Assumptions copy_fixed_points.
```

The proof builds the relation between `f x` and `g y` with `respects x y r`, then uses the native path rule `Param01_paths`. Both `e` and the operation law are theorem parameters, and the result is closed under the global context. To work in the opposite direction, a named `Param44.Rel B A` can be defined as `Param44_sym A B graph_e` and registered under the head `B`. [Native path transfer](../Tests/Trocq/NativePathTest.v) · [Path rules](../vendor/trocq/generic/Param_paths.v)

## 3. Pull back a dependent section

Let `f : A → A'`, with families `F : A → Type` and `G : A' → Type`. We want a section of `F` given a section of `G`. The additional input is fiberwise: for related indices `x,y`, you can turn a `G y` into an `F x`. Write the relation proof as an explicit argument so that Trocq can use it under the binder.

```coq
Section Sections.
  Context (A A' : Type) (f : A → A').
  Local Definition indices : Param2a0.Rel A A' := mkParam2a0 f.
  Context (F : A → Type) (G : A' → Type).
  Context (pull : ∏ (x : A) (y : A'), indices x y → G y → F x).
  Local Definition fibers (x : A) (y : A') (r : indices x y) :=
    mkParam01 (pull x y r).
  Trocq Use indices fibers.

  Definition pull_section (s : ∏ y : A', G y) : ∏ x : A, F x.
  Proof.
    ltac1:(trocq to (forall y : A', G y)).
    exact s.
  Defined.
End Sections.
Print Assumptions pull_section.
```

`mkParam2a0 f` supplies both the index map and a way of producing evidence for related indices from `f x = y`. In particular `x` is related to `f x`. The intended value of the resulting section at `x` is `pull x (f x) r (s (f x))` for that evidence `r`. Trocq constructs it using **`Param01_forall`**. Both families depend on their argument. This transfer has no global axioms. [Dependent-product example](../vendor/trocq/tests/unit_simplePi.v) · [Mathematical rule](../vendor/trocq/std/Param_forall.v)

## 4. Ask for a stronger class when the statement uses it

Choose a class by what the next proof needs. For `R : A → B → Type`, 1 supplies a map `f`, 2a converts `f a = b` to `R a b`, 2b converts `R a b` to `f a = b`, and 3 supplies both conversions. Level 4 also proves that converting a relation witness to a path and back recovers that witness. Apply this independently in the forward and reverse directions. A registration can be weakened to the fields a consumer requests. [Directional records](../vendor/trocq/std/Hierarchy.v)

For example, suppose a lemma for moving from `Q Y` to `P X` requires a `Param2b0.Rel X Y`. Ask for precisely that in its type. Applying the lemma to **function spaces** now requires Trocq to turn evidence that functions are related into a path of functions.

```coq
Section StrongArrow.
  Context (A A' B B' : Type).
  Context (dom : Param02a.Rel A A') (cod : Param2b0.Rel B B').
  Context (P Q : Type → Type).
  Context (use_graph : ∏ X Y, Param2b0.Rel X Y → Q Y → P X).
  Local Definition on_graph X Y (r : Param2b0.Rel X Y) :=
    mkParam01 (use_graph X Y r).
  Trocq Use dom cod on_graph.

  Definition arrow_graph (q : Q (A' → B')) : P (A → B).
  Proof. ltac1:(trocq to (Q (A' → B'))). exact q. Defined.
End StrongArrow.
Print Assumptions arrow_graph.
```

The generated argument of `on_graph` is `Param2b0_arrow_ext (@Equivalence.path_from_homotopy) A A' dom B B' cod`. The domain supplies its reverse `02a` data and the codomain its forward `2b0` data. The tactic supplies the registered forward map of `funext_equiv`. The outer goal still needs only class `01`. A lemma that consumes the class makes that requirement part of the translated statement. There is no class number to pass to `trocq to`. For a class with a 4, the function rule takes a second, independently instantiated extension function and the evaluation theorem `happly_funext`. [Strong-arrow test](../Tests/Trocq/FunextTest.v) · [Function coverage](../Tests/Trocq/FunextCoverage.v)

## 5. Use univalence directly or through a sort rule

If you already have a full relation `r` between two particular types, you can get a native path and transport a value in any one family. Both inverse laws are available as ordinary theorems.

```coq
Section Paths.
  Context (A B : Type) (r : Param44.Rel A B).
  Definition type_path : @Equality.eq Type A B := relation_path r.
  Example recover_relation : path_relation type_path = r :=
    path_relation_section r.
  Example recover_path (p : A = B) : relation_path (path_relation p) = p :=
    relation_path_section p.
  Definition move_in_family (F : Type → Type) (a : F A) : F B :=
    transport F type_path a.
End Paths.
Print Assumptions relation_path_equiv.
```

`relation_path` applies `ua` to the equivalence extracted from `r`. `path_relation` transports the identity relation along a type path. For a single indexed value, `move_in_family` is the direct proof. Using either of those maps on a fixed relation does not exercise the generator for `Type`. [Inverse laws](../vendor/trocq/std/RelPaths.v) · [Decoder](../vendor/trocq/std/TypeWitness.v)

To see the generator work, let a lemma consume a full relation between the *arguments* of two type families. Then apply it to `Type@{i}` itself, an inhabitant of the larger `Type@{j}`.

```coq
Section UniverseTransfer.
  Universe i j.
  Constraint i < j.
  Context (P Q : Type@{j} → Type).
  Context (use_full : ∏ X Y, Param44.Rel@{j} X Y → Q Y → P X).
  Local Definition on_full X Y (r : Param44.Rel@{j} X Y) :=
    mkParam01 (use_full X Y r).
  Trocq Use on_full.

  Definition at_universe (q : Q Type@{i}) : P Type@{i}.
  Proof. ltac1:(trocq to (Q Type@{i})). exact q. Defined.
End UniverseTransfer.
Print Assumptions at_universe.
```

You supply `use_full` for the two families. The only registration here is `on_full`. Trocq constructs the relation between the two occurrences of `Type@{i}` and passes it to `on_full` as `Param44_Type44 (@relation_path) (@path_relation_section)`. The carrier relation relates small types `X,Y` by `Param44.Rel X Y`. Map4 needs the section in exactly the direction `path_relation (relation_path r) = r`. The completed `at_universe` uses `ua` and `ua_counit`. The full equivalence `relation_path_equiv` also uses `ua_unit` to prove the other composite.

A type-valued goal alone does not force univalence. The repository's `weak_universe` asks for class `2a2a`, selects `PParam2a2a_Type map0 map0`, and is closed under the global context. For a deeper example, `transfer_sections` selects both `Param40_forall_ext` and `Param04_Type44` inside a transfer of sections `∀ X, ∀ x : X, F X x`. [Weak, nested and dependent transfers](../Tests/Trocq/UniverseTest.v) · [Exact rule and assumption checks](../Tests/Trocq/check-univalence.py)

## 6. Derive a relation for your datatype

For a universe-polymorphic inductive, give Rocq the source definition and request the `trocq_poly` derivation. Here `Box_R` relates two boxes by relating their contents. `box_R` is its constructor. `Box_rel44` lifts a full relation on the contents to a full relation on boxes.

```coq
From Trocq Require Import Relnm.

Inductive Box@{u} (A : Type@{u}) : Type@{u} := box (x : A).
#[only(trocq_poly)] Elpi derive Box.
Check Box_R.
Check box_R.
Check Box_rel44.
Trocq Use Box_rel44.

Section Boxes.
  Universe i.
  Context (A B : Type@{i}) (elements : Param44.Rel@{i} A B).
  Context (P Q : Type@{i} → Type).
  Context (use_box : ∏ X Y, Param44.Rel@{i} X Y → Q Y → P X).
  Local Definition on_box X Y (r : Param44.Rel@{i} X Y) :=
    mkParam01 (use_box X Y r).
  Trocq Use elements on_box.

  Definition boxed (q : Q (Box B)) : P (Box A).
  Proof. ltac1:(trocq to (Q (Box B))). exact q. Defined.
End Boxes.
Print Assumptions boxed.
```

`Trocq Use Box_rel44.` makes the lifting available to the tactic. You then supply the element relation and a lemma requiring the lifted class. The proof contains `Box_rel44 A B elements` and is closed under the global context. You can also apply the generated rule directly. Here both applications appear in **one declaration**, and the carriers have explicitly ordered universe levels.

```coq
Section TwoInstances.
  Universe low high.
  Constraint low < high.
  Context (S : Type@{low}) (L : Type@{high}).
  Definition box_relations_twice :
    Param44.Rel (Box S) (Box S) × Param44.Rel (Box L) (Box L) :=
    (Box_rel44 S S (id_Param44 S), Box_rel44 L L (id_Param44 L)).
End TwoInstances.
```

The same pattern works for the recursive `Tree` in the inductive fixture. It includes constructor witnesses and checks the reference to `Tree_rel44` in a completed transfer. The strict derivation checks its prerequisites. On the pinned toolchain Rocq can print an `unsupported-attributes` parsing warning for `only` even when the derivation succeeds. Check the declarations and their use in the finished proof. [Recursive transfer and template examples](../vendor/trocq/tests/inductives/polymorphic.v) · [Derivation entry point](../vendor/trocq/generic/inductives/Relnm.v)

## Inspect the result

`Print first_transfer.` displays a body. `Print Assumptions` reports transitive axioms. `About` with universe printing enabled reports polymorphism and constraints. The project also supplies a command to check that a named constructor or witness occurs **directly** in a finished declaration and that its dependency closure uses native paths. These checks distinguish direct use of a strong constructor from a successful proof obtained by weakening.

```coq
From HoTTM.Tests.Trocq Require Import EqualityAudit.
Elpi audit_paths "refute_denial" "Param01_arrow".
Elpi audit_paths "copy_fixed_points" "Param01_paths" "Param01_forall".
Elpi audit_paths "pull_section" "Param01_forall".
Elpi audit_paths "arrow_graph" "Param2b0_arrow_ext" "HoTTM.Foundation.Equivalence.path_from_homotopy".
Elpi audit_paths "at_universe" "Param44_Type44" "relation_path" "path_relation_section".
Elpi audit_paths "boxed" "Box_rel44".
Set Printing Universes.
About at_universe.
Unset Printing Universes.
```

Section inputs such as `back`, `pull` and `use_full` become arguments of the finished definitions. They account for the mathematics a caller must supply. They are distinct from global axioms reported by `Print Assumptions`.

| Completed definition | Rule or operation to look for | Global axioms in this checkout |
| --- | --- | --- |
| `first_transfer`, `choose_C` | `comap` of the named one-way relation | None |
| `refute_denial` | `Param01_arrow` with the De Morgan graph | `ua`, `ua_counit` |
| `copy_fixed_points` | `Param01_paths` and the supplied operation law | None |
| `pull_section` | `Param01_forall` with its dependent fiber witness | None |
| `arrow_graph` | `Param2b0_arrow_ext` with the forward map of `funext_equiv` | `ua`, `ua_counit` |
| `at_universe` | `Param44_Type44` with encoder and section | `ua`, `ua_counit` |
| `boxed` | `Box_rel44` applied to `elements` | None |

### When a transfer fails

| Symptom | What to inspect or change |
| --- | --- |
| No translation is found, or the remaining goal has an unexpected head | Run `Trocq Print Translations A.` for the source head. Check directions first. To turn a goal `A` into a goal `B` you need a map back. Register named relations with `Trocq Use`. Named local definitions for composite endpoints, as in the De Morgan example, give the registry heads it can index. Use `to` or `RelatedWith` to select between alternatives. |
| A domain or fiber witness is missing | Read the type of the consumer and work inward. For a goal-level dependent product, a bare map on indices does not supply the evidence required by the fiber rule. Compare `indices` and `fibers` above. A witness for each operation mentioned in a statement may also be needed. [Class dependencies](../vendor/trocq/elpi/class.elpi) |
| A strong rule asks for function extensionality or a relation path | Import `HoTTM.Infra.Trocq.Bridge` along with the tactic. It registers the actual polymorphic proofs. `Trocq Use` registers an ordinary translation for a head and serves a different purpose. [Bridge](../Infra/Trocq/Bridge.v) |
| The proof works, but you expected another rule | Read the default `[solve]` trace, `Print` the transparent definition, or assert a direct dependency as above. `Trocq Usage.` advertises `Trocq Logging`. In the default pinned environment the four level-setting commands fail while adding the database clause (`level.debug is unknown`, for example). The default trace and `Trocq Print Translations` work with the imports above. |
| Source and target sorts are incompatible | The sort case checks convertibility. A strict constraint `h < i` prevents replacing `Type@{i}` by `Type@{h}` in the example above. Independent polymorphic instances are supported. A change of universe is a different mathematical request. [Negative test](../Tests/Trocq/UniverseTest.v) |
| The goal contains a raw match or fixpoint | The annotated translator handles named references, bound variables, sorts, functions, products and applications. For an unsupported term form, expose it as a named definition and supply a lemma relating its applications, or prove that step directly. [Implemented term cases](../vendor/trocq/elpi/aterm.elpi) |
| A polymorphic inductive or constructor is rejected | Use the Trocq derivation hook on the pin. The local template path handles unindexed non-record inputs with uniform type parameters. Its fixture covers recursion and two template parameters. For other supported inputs with a suitable binary relation already proved, register the relation **and its constructors** with `Elpi derive.param2.register` before deriving the hierarchy. A genuinely fixed source parameter remains restricted. For indexed data, the full automatic map builder has an explicit limit. A hand-proved rule such as the vector relation is available independently. [Manual product registration](../vendor/trocq/generic/Param_prod.v) · [Limits and negative control](../vendor/trocq/tests/inductives/polymorphic.v) |

### Choosing the proof method

| What you have and what you need | A practical choice |
| --- | --- |
| `a : A`, `e : A ≃ B` and a goal `B` | Use `e a`. For the other direction use `eqvInv e`. |
| A type path `p : A = B` and a value of `F A` to move to `F B` | Use `transport F p` on the value. If you have an equivalence and specifically need the path, `ua e` supplies it. |
| A representation with a convenient existing theorem, and a goal with several occurrences, varying indices or functions in negative position | Register the representation and operation/fiber witnesses, then use `trocq to`. The same registrations can serve subsequent theorems. |
| A short native proof, or a step that the available relations do not justify | Apply the native lemma or use ordinary path induction. The cost of building a relation is worthwhile when it simplifies the target proof or serves other proofs. |

## Reproduce the examples

This tutorial uses the live Logic development. Inside `nix develop`, build its imports, then compile the tutorial and its test-only audit command in a temporary directory. [Live integration target](../Makefile) · [Audit command](../Tests/Trocq/EqualityAudit.v)

```sh
make -j8 integration
guide_dir=$(mktemp -d)
mkdir "$guide_dir/audit"
cp Tests/Trocq/EqualityAudit.v "$guide_dir/audit/"
awk '/^```coq$/ { copying=1; next } /^```$/ { copying=0 } copying' \
  docs/trocq-tutorial.md > "$guide_dir/Tutorial.v"
guide_rocq() {
  action=$1
  shift
  rocq "$action" -Q "$guide_dir" '' -R "$DUNE_BUILD_DIR/default" HoTTM \
    -Q "$DUNE_BUILD_DIR/default/Foundation" HoTTM.Foundation \
    -Q "$DUNE_BUILD_DIR/default/Infra/Core" HoTTM.Infra \
    -Q "$guide_dir/audit" HoTTM.Tests.Trocq \
    -R "$TROCQ_PREFIX/Trocq" Trocq -R "$TROCQ_BUILD_ROCQPATH/elpi" elpi "$@"
}
guide_rocq compile -q -noinit -exclude-dir Core "$guide_dir/audit/EqualityAudit.v"
guide_rocq compile -q -noinit -exclude-dir Core "$guide_dir/Tutorial.v"
guide_rocq check -silent Tutorial
```
