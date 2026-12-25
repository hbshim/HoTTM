# Running the product examples

The examples target Rocq 9.1.1 with `-noinit`. The [extractor](check_examples.py) reads plain `rocq` and `coq` blocks in order. The `rocq excerpt` block shows library declarations already provided by the import. The [importing file](ProdInductiveClient.v) checks visibility, coercions, literals, computations and assumptions in a separate process.

With the project libraries built through `Foundation/Categories.v`, run these commands from the repository root inside `nix develop`.

```sh
work=$(mktemp -d)
(
  set -eu
  python3 docs/examples/check_examples.py docs/ProdInductive.md > "$work/ProdInductiveGuide.v"
  cp docs/examples/ProdInductiveClient.v "$work/"
  cd "$work"
  set -- -Q "$DUNE_BUILD_DIR/default/Infra" HoTTM.Infra \
         -Q "$DUNE_BUILD_DIR/default/Foundation" HoTTM.Foundation \
         -Q . HoTTM.docs.examples
  rocq compile -q -noinit "$@" ProdInductiveGuide.v
  rocq compile -q -noinit "$@" ProdInductiveClient.v
  rocq check -silent "$@" HoTTM.docs.examples.ProdInductiveClient
)
```

The [documentation build](dune) also provides the target `docs/examples/ProdInductiveClient.vo`.

## Checking the plugin version

Test a fresh declaration in the process you are using. The [optional child](../ProdInductive.md#nested-children-and-inherited-fields) in `Wrapped` exercises recursive fields through a flattened parent. The [`Marked` example](../ProdInductive.md#local-aliases-and-public-names) exercises renaming and the structure query. Check `MarkedStructure` for the fields `point loop`. The [`Worker` example](../ProdInductive.md#inheriting-argument-names-and-avoiding-capture) uses a renamed implicit argument. In [FunctionFields](../../Tests/StructureNamespaces/Branches.v), look for `{U}` after the structure argument in `About IndexedUse.op.` and on both projections of `Operations`. The [client](../../Tests/StructureNamespaces/BranchClient.v) supplies this unused binder by name. If a fresh process and the editor disagree, compare their loaded plugin and libraries. Replaying text in an existing process keeps its native plugin.

## Constructor feature matrix

The [programming chapter](../ProdInductive.md#alternatives-and-indexed-families) introduces the language. The following clients exercise the public interface in a fresh Rocq process.

| Feature | Declaration and observable result |
|---|---|
| Unindexed alternatives, both orders | [Choice and Flipped](../../Tests/StructureNamespaces/Branches.v) give `Choice.left.key_pred n = Fin n` and `Flipped.right.law_admissible t = (t = t)`. |
| Repeated field labels | [Forward.D and Reverse.D](../../Tests/StructureNamespaces/BranchClient.v) have both `any.pred x = (x = x)` and `zero.pred x = (x = Two.zero)`. The client proves `inconsistent` at one. |
| Ordinary derivation | [Selection](../../Tests/StructureNamespaces/Branches.v) and [Pick](../../Tests/StructureNamespaces/BranchClient.v) derive all three families by constructor, reject an ambiguous type and discharge a section. |
| Literal selection | [Inference.Palette](../../Tests/StructureNamespaces/Branches.v) needs explicit parameters. [AnyCase](../../Tests/StructureNamespaces/BranchClient.v) supplies labels in reverse order through a module alias. |
| Indexed recursion | [Walk, Rev, Trace and Backward](../../Tests/StructureNamespaces/Branches.v) compute in [read_step, read_reverse, append and append_rev](../../Tests/StructureNamespaces/BranchClient.v). A nullary branch has just a result path at a prescribed index. |
| Computed, repeated and dependent indices | [Shift, Diag, Free, At and Total](../../Tests/StructureNamespaces/IndexWitness.v) cover empty, repeated, free, independent and dependent coordinates. `Total.put.pack J (i,j) (i,(j,refl _))` computes on variables. |
| Noninjective map | [Tab](../../Tests/StructureNamespaces/IndexWitness.v) has distinct entries over zero, no entry over one and both round trips for a general map. |
| Two witnesses | [detect and two_witnesses](../../Tests/StructureNamespaces/IndexWitness.v) recover the stored loop. Distinguishing the swap from reflexivity uses `ua` and `ua_counit`. |
| Projection domains and inherited fields | [Display, Stored and Action](../../Tests/StructureNamespaces/BranchClient.v) check a reconstructed parent, stored parent, function coercion and fixed-parent alias. [Partial](../../Tests/StructureNamespaces/Branches.v) refutes a whole-type projection into the empty type. [Inference.Indexed](../../Tests/StructureNamespaces/Branches.v) computes with an inherited index. |
| Constructor coercions | [Envelope, Other and Diamonds](../../Tests/StructureNamespaces/Branches.v) cover indexed and unindexed insertion, ambiguous paths and a qualified alternative. [The importing client](../../Tests/StructureNamespaces/BranchClient.v) uses both injections. |
| Universes and argument modes | [Levels and Modes](../../Tests/StructureNamespaces/BranchClient.v) apply both branches with explicit and inferred arguments under independent levels. |
| Diagnostics and rollback | [Rejections](../../Tests/StructureNamespaces/Branches.v) includes a later collision, forbidden field sorts and negative recursion. [Interactive probes](../../Tests/Integration/check-constructor-branches.py) check undo, reset, imported assumptions and five malformed declarations. |
| Editor | [LivePredicates](../../Tests/Integration/LivePredicates.v) checks a new family through Dune. [Proof General](../../Tests/Emacs/hottm-pg-structure-tests.el) checks discovery and insertion with a proof open. |
| Combined checks | [Additional](../../Tests/StructureNamespaces/BranchClient.v) checks a dependent triple, sharing two parents in both orders, a coercion diamond from each record, a module alias, notation for the family, and distinct coercion sources in both orders. |

## Constructor selection in the implementation

The [ordinary selector](../../Infra/plugin/derive_inductive_predicates.ml) converts Rocq’s one-based constructor number to the same array slot for the checked telescope, number of declarations, sort checks and result. Only a singleton has an unambiguous default. [Namespace registration](../../Infra/plugin/prod_inductive_namespace.mlg) visits every constructor and preserves the parameter conventions on each. The [printer](../../Infra/plugin/inherited_fields.ml) keeps the parsed surface of the entire declaration.

[Branch generation](../../Infra/plugin/constructor_branch.ml) creates one record per selected argument list. The [literal registry](../../Infra/plugin/structure_literal.ml) maps that record back to its actual constructor, including after module substitution. [Structure queries](../../Infra/plugin/structure_query.ml) and [editor insertion](../../Infra/emacs/hottm-pg.el) distinguish selecting that constructor from building its data record. The remaining first-constructor accesses are confined to genuine one-constructor records, including [inherited parents](../../Infra/plugin/structure_inheritance.ml), the generated data record and ordinary record literals. Only a branch projection or reconstructed parent on its own record can contribute a coercion from that record.
