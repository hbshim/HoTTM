# Repository Guidelines

HoTTM formalizes mathematics in Homotopy Type Theory using Rocq 9.1.1 with `-noinit`. Inspect HoTTM definitions before adapting external proofs. The user directs mathematical design. Construct proofs independently and explain obstructions or missing assumptions without changing the statement.

## Mathematical foundations

Use native `Equality.eq` (`=`), path induction, transport, homotopies, univalence, and derived function extensionality. Preserve proof relevance and higher identity information. New axioms, UIP, proof irrelevance, truncation, classical principles, and additional coherence assumptions require mathematical justification and explicit authorization. HoTTM accepts excluded middle for `hProp` through `Logic.lem` and derives `Logic.dne`. Use them directly in ordinary classical arguments. Preserve constructive proofs, supplied computational decisions and mathematical comparisons of logical principles. Check the distinction with `Print Assumptions` when changing a proof or its hypotheses. Keep mathematics independent of external foundations. Reserve Corelib for infrastructure and tactics.

Default to flat `Prod Inductive` for named structures described by Sigma bundles. Declare maps, data, witnesses, and coherences directly as fields. Use `S.f_pred` for each nonfinal field and `S.pred` for the last. Every field uses the same calculation. When its dependencies and candidate account for all fields, the predicate gives the field type on its dependencies. Otherwise it takes the candidate and returns the remaining fields in declaration order. Name a new final field `witness` when it stores the defining condition. Preserve existing projection names. Use `Derive Completions` for the data still needed after supplying a candidate, including an independent earlier field. Avoid handwritten duplicates and named aliases of nested Sigma bundles. Use ordinary Sigma types for dependent pairs, total spaces, and existential constructions. Use ordinary `Inductive` for sums and recursive data. Justify `Record`, `Class`, and coercions by their construction, elimination, or computation benefits. Construct `hProp` with named fields `{| hProp.type := A; hProp.witness := p |}`. Use `isProp A` for the generated condition `hProp.pred A` and `hProp.witness P` for its evidence in a bundled proposition.

Distinguish judgmental equality, paths, equivalences, retractions, and implications. Prefer transparent constructions. A change of representation may require explicit conversions and propositional round trips. Use `refl` for judgmental computations and prove the remaining paths. Preserve the directions of maps, unit and counit paths, and relations. Reducing a proof goal from `P` to `Q` needs evidence from `Q` to `P`. Use the weakest sufficient structure and prove each inverse law that an equivalence requires.

Use the standard mathematical statement from the HoTT Book when it supplies the intended interface. Reuse existing operations and remove redundant formulations when migrating callers. Eliminate only the paths or variables the argument needs. Explicit `match` belongs in primitive infrastructure, implementations of eliminators and private HIT machinery when the reduction of the match implements the rule. Use `change` to state a convertible goal. Choose `cbv`, restricted unfolding, `cbn` or `simpl` for the computation needed by that argument. For computational interfaces, use transparent proofs and test judgmental reduction both on constructors and with the remaining inputs held variable. Record any propositional comparison that a migration requires.

Write equality inversion as `p⁻¹%_eq` and concatenation as `(p · q)%_eq`. Mark the outermost operation in each connected path expression, as in `(p⁻¹ · q · r)%_eq` and `(p · q)⁻¹%_eq`. Give path operands the equality head scope and keep other uses of the symbols in their own mathematical scopes. [Rocq notation scopes](https://rocq-prover.org/doc/v9.1/refman/user-extensions/syntax-extensions.html#notation-scopes)

Compare requests with these guidelines and the existing definitions before implementation. When they conflict, name the guideline, explain the concrete consequence, and propose the smallest consistent correction before proceeding. Clarify whether the user intends a policy revision. Record accepted revisions and other reusable decisions here or in the relevant documentation. Keep examples and migration details in `docs/`.

## Synthetic equality, univalence and transfer

Develop ordinary mathematics in the internal language of dependent type theory. Choose statements by mathematical clarity, then by the use they make of synthetic identity, univalence and categorical structure, then by mathematical reuse. Consider computational and implementation costs after those questions. State the universal property and the role of the data when these explain a construction.

When the intended conclusion identifies two objects, seek an equality. For types in a suitable common universe use `ua`. For structures, identify the carrier and prove that transport identifies the structure, using an established structure identity principle where available. Use substitution to move operations, dependent constructions and their laws together. When adapting an argument from the literature, inspect repeated invariance or coherence proofs for a single identification that accounts for them.

Keep an explicit equivalence when the correspondence, its maps or inverse laws are the subject, when it constructs the identification, or when the universe or computation contract calls for it. If practical cost determines a mathematical interface, document the affected client and evidence such as a failed conversion, necessary universe constraint or measured cost.

Apply an equivalence as a function (`e x`). Keep explicit uses of the field `eqv` in implementations that construct or inspect equivalences. To prove equality of dependent functions, use the identification `funext f g` with `trocq_path` to pass to pointwise equality. Before the Trocq bridge, or when transfer changes a required universe signature, apply the computational companion directly as `funext_equiv f g h`. Check judgmental computation on variable inputs.

Investigate Trocq when transferring results between representations. Inspect existing registrations, variance, available relations, and the equivalence companion of a univalent equality. Reuse the established bridge when it gives the intended statement. Check the transferred assumptions, direction and any required computation. Improve shared registrations or the bridge when recurring examples demonstrate a missing capability. [Terminology](docs/terminology.md) · [Trocq tutorial](docs/trocq-tutorial.md) · [Transfer architecture](docs/trocq-architecture.md)

## Adapting mathematics to HoTTM

Read the existing HoTTM definitions and their consumers before selecting results from another library. Formulate each result in HoTTM's mathematical vocabulary. Look for a more general existing construction and use it when it supplies the required mathematics. Coq-HoTT provides reference statements, proofs and implementation experience. Its names, interfaces and organization carry no presumption of adoption.

Distinguish implementation of an agreed specification, technical improvement within its interface, and a decision about mathematical architecture. The user may delegate the first two. Obtain the user's explicit approval for the third. Identify missing mathematical units and integrate them incrementally as their interfaces are reviewed. Preserve HoTTM's bundled structures, equality-valued identifications, explicit eliminators and distinction between mathematics and mechanical automation. Check public use and computation as well as compilation. Resolve conflicts with imported proofs in favor of the agreed HoTTM interface and record the correspondence in the porting workspace.

## Mathematical terminology

Use `eq`, `equality`, or the name of the operation (such as `lift`) when naming a construction involving synthetic equality. This applies to local lemmas and generated names as well as public declarations. Reserve `path` in a new name for a distinct mathematical object, such as a topological path.

In descriptive theorem names, use nouns for laws (`reflexivity_implies_denseness`) and match the verb to a compound subject (`symmetry_and_transitivity_imply_quasi_reflexivity`). Use adjectives for properties of a stated object. Between laws, `iff` denotes logical equivalence and `eq` denotes a proved equality of their types.

Describe standard results by their mathematical content or conventional theorem names. Add personal attribution for a mathematical result when the user requests it. Preserve provenance and copyright notices for adapted code and text.

Name public mathematical structures, operations and generated identifiers for their mathematical meaning. Look up an unfamiliar construction before coining a term. For ordinary category theory use Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed. (1998), and Jiří Adámek, Horst Herrlich and George E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*. For higher-dimensional and globular structures use Tom Leinster, *Higher Operads, Higher Categories* (2004). For ∞-categories and ∞-topoi use Jacob Lurie, *Higher Topos Theory* (2009). Where conventions differ, choose the one appropriate to the setting and document the distinction at the public interface. Keep each construction's hypotheses determined by its mathematics. [Mac Lane](https://doi.org/10.1007/978-1-4757-4721-8) · [Adámek–Herrlich–Strecker](https://tac.mta.ca/tac/reprints/articles/17/tr17.pdf) · [Leinster](https://webhomes.maths.ed.ac.uk/~tl/hohc/) · [Lurie](https://www.math.ias.edu/~lurie/papers/HTT.pdf)

Write public names and documentation for mathematicians who may use a different proof assistant. A familiar library spelling is evidence of that community’s usage. Check the mathematical literature for the construction, its universal property, and any truncation hypotheses. When a local term aids correspondence, identify its community and give the mathematical term at first use. Internal names may describe the implementation.

For graph-based HITs, distinguish the input graph, its realization as a homotopy type, and its description as the homotopy coequalizer of the domain and codomain maps. Use *set quotient* for the construction with set-truncated output. Kraus and von Raumer explain the Lean HoTT terms *quotient* and *typal quotient* and why their unrestricted coequalizer can realize the circle. Use this paper as a supplementary example of how to choose terminology across communities. [Kraus–von Raumer (2019), §I.B](https://pure-oai.bham.ac.uk/ws/files/84880431/Path_Spaces.pdf#page=2) · [arXiv v2, §1.2](https://arxiv.org/pdf/1901.06022v2#page=2)

Maintain one concise, two-column [terminology dictionary](docs/terminology.md) pairing type-theoretic terms with categorical or ordinary mathematical terms. Add a short qualification only when the correspondence needs it. Keep the table in the [manual introduction](docs/HoTTM-manual.md#mathematical-language) synchronized. Put code names, examples and longer mathematical discussion in the manual.

Name a namespace for the mathematical object. Use its file module where sufficient and qualify short operation names at their points of use. For example, `TypeSequence.incl` supplies the canonical legs and `TypeSequence.cocone` supplies their compatibility. In the manual and private study guides, distinguish definitions, universal properties, model interpretations, equivalences and synthetic equalities, with their hypotheses. Apply the equality, univalence and Trocq principles above when formulating the mathematics.

## Foundational order

Maintain one cumulative order across mathematical and infrastructure files. Each public stage exports its immediate predecessor and introduces facilities as soon as their mathematical prerequisites exist. Keep implementation modules and external notation behind the stage that exposes them. Ordinary subjects import `HoTTM.Foundation` directly or through a mathematical dependency that exports it. Choose subsequent subject imports by need. Keep [the ordered table](Foundation/Dependencies.md) and its fresh-client regression in step with the compiled dependencies.

Use `Category` and `Groupoid` for the general structures. State hom-set truncation, universe-relative smallness, categorical univalence and the coherence needed by a construction separately.

Keep conceptual dependencies distinct from cumulative imports. Formulate diagram algebra for the weakest needed categorical structure, and pull back hom-families along arbitrary maps of object types. Track the witnesses needed for higher pasting and functoriality. Use opposites for dual results when their computations agree. Keep the subdivision, iso-comma law and mapping-category questions explicit when extending these interfaces. [Categorical mathematics](docs/categorical-equality.md#finite-coherence-and-open-questions)

## Source ownership

- The cumulative prefix through `Foundation/Equivalence.v` is the stable input used to bootstrap Trocq. Its sources, including tactics and numerals, are listed in `tools/live-build.py`. Changes require mathematical justification and explicit authorization.
- Active mathematics includes `Foundation/{Logic,NaturalNumber,Relation,Set}.v`. Preserve unfinished proofs and edit these files only when explicitly tasked.
- `vendor/trocq/` holds the backend and Elpi rules. `Infra/TrocqBridge.v` exposes transfer tactics. `Infra/TrocqHITTranslation.v` implements the Elpi translation of higher inductive signatures to free equality groupoids. Maintain the [infrastructure file map](Infra/README.md) alongside the [dependency table](Foundation/Dependencies.md) whenever a file or its point of introduction changes. Keep the remaining infrastructure theories in `Infra/*.v`, each elementary tactic in its own named, documented file under `Infra/Tactics/`, all OCaml vernacular sources and their library stanzas in `Infra/plugin/`, and optional editor support in `Infra/emacs/`. Isolate substantial backend work in a separate worktree and preserve uncommitted edits.

## Universe minimization

Prefer fewer exported universe parameters when the same mathematical instances are available. Preserve genuinely independent levels. Before dropping a proof parameter, replay clients under their former constraints, check judgmental computation at matching instances, and verify any required comparison between independently instantiated witnesses.

`Foundation/BasicTypes.v` exports `Unset Universe Minimization ToSet`. Use that default for new mathematics. It leaves flexible levels available when their only lower bound is `Set`. Rocq can still minimize other levels. State the independent levels of mathematical inputs, outputs and universe-indexed constructions explicitly when inference identifies them or leaves an unintended bound.

Review exceptions at the smallest useful scope. Compare the same source with the flag on and off, using the same compiler and dependencies. Inspect types and constraints after section discharge, including generated schemes. Test strictly ordered universes, constructor reduction, open inputs and the callers that rely on the interface. Replay those clients against the complete revised dependency chain. An override that matters with the previous imports can become inert after an upstream change. A smaller list of universe parameters alone establishes neither generality nor speed.

Foundational interfaces and generated commands warrant closed universe clients because their choices propagate through the library. In ordinary developments, prefer legible proofs. A local setting can be appropriate for a concrete small model, for generated eliminators with a fixed target sort, or when it preserves a useful interface that would otherwise require repeated annotations. Document the declarations and the observed effect. Compare compilation time and compiled size separately when performance informs the choice. [Universe minimization in HoTTM](docs/universe-minimization.md)

## Choosing an elimination rule

In ordinary mathematics, prefer a named elimination rule or an established HoTTM tactic when it expresses the argument well. Use `destruct` on ordinary inductive data when the constructor cases give a substantially simpler proof and keep the mathematical reasoning visible. Other grounds include simplifying a dependent motive, removing unnecessary universe parameters or constraints, preserving independent levels, reducing kernel term size, or improving measured compilation time.

When implementing a foundational eliminator, prefer `destruct` if applying a named rule would restrict its universe generality. For example, the primitive implementations of `eq_dom_rect` and `eq_cod_rect` admit the closed context `@{i m |}`. Keep induction when a step needs a recursive hypothesis. For `FreeEqGrpd` and other HITs, use the specified eliminators and computation rules. Never bypass their path or coherence methods by case analysis on the underlying representation.

Avoid mechanical replacements of `elim`. If the advantage is unclear, compare the proofs at the same statement and choose the mathematically clearer, more economical implementation. Tactic spelling alone predicts neither kernel term size nor compilation time. For a universe claim, check a closed declaration. For a change to a transparent interface, check constructor reduction and conversion on variable inputs at the former universe instances. When a comparison establishes a reusable criterion, add its checked example or measurement to the guide. [Elimination guide and checked examples](docs/primitive-elimination.md)

## Proofs and implementation

Use `Foundation/Equality.v` as the reference for handwritten mathematics. Introduce the data in the order of the argument. For ordinary two-endpoint path induction, prefer `elim p.` or `elim p using eq_rect.`. Explicitly `revert` dependent data that belongs to the motive, then introduce it at the constructor. For a fixed source use `eq_dom_rect`. For a fixed target use `eq_cod_rect`, also available as `eq_cod_based_rect`. Document a universe or open-term obstruction at the implementation or its regression test. [Equality foundation](Foundation/Equality.v)

Name intermediate paths when they explain how the endpoints are related. Use `lhs`, `rhs` and `inverse` to state the endpoint change, and use path laws for propositional steps. Write `refl x` for the identity at `x` and use the `refl` tactic for judgmental equalities. A direct expression is appropriate when it already displays the construction. `Eq.concat`, `Eq.assoc`, the cancellation and division laws, `transport`, `ap`, `apd`, `Sig.base_change` and `Sig.lift_assoc` give examples at different scales.

The mathematician chooses the operation. Its mechanical execution may be automated. Keep `auto` and proof search out of handwritten arguments. `cancel_concat` cancels common boundary factors, `simplify_concat` applies the path algebra laws, and `eq_elim` selects an applicable established equality eliminator in the supplied context. Preserve `cancel_concat?`, `simplify_concat?`, and `eq_elim?`. Give new tactics an inspectable mathematical contract and provide a preview when the proposed operation benefits from one. Intermediate reassociations, congruences and proof terms may stay internal. [Reduction and elimination examples](docs/tactics.md)

Indent proof steps two spaces. Prefer short proofs, existing lemmas, and underscore-separated names such as `lem_dne_equiv`. Preserve public interfaces and the generated `_equiv` suffix. Support Ltac2, the default proof mode. Inspect callers and pinned Rocq/Elpi APIs. Generate companions through the proof-completion hook, preserving the constructed equivalence and its universes.

Axiomatic `ua` propositionally identifies `transport (λ T : Type ↦ T) (ua e) x` with `eqv e x`. When a mathematical client requires judgmental computation with that map, retain it as the computational companion of the identification. Reuse Trocq’s `ParamMN` rules to preserve graphs, inverse maps, coherence, and function-domain contravariance. Use `Defined.` for computational proofs. Check reduction with `refl` or controlled `cbv`.

## Build and test

Enter `nix develop` at the repository root. Keep the required tools and native dependencies in the pinned environment. Encapsulate platform-specific provisioning in the flake. Use source inputs and a machine-local cache throughout.

Maintain the optional Proof General integration in `Infra/emacs/`. Keep personal editor settings outside the repository. Verify editor changes with the documented independent Emacs setup and live Rocq sessions for both ordinary scripts and HoTTM.

After a substantial foundation or plugin revision, build and run integration from a source-only checkout with a new, empty build directory. Verify the exact tree intended for publication. Record the systems actually tested and distinguish evaluation of a platform configuration from execution there. Keep the ordinary cache available when investigating incremental behavior.

Check a change to a native generator by declaring fresh objects in a newly started Rocq process and through `dune rocq top`. Exercise a source edit directly through the Dune toplevel in the disposable isolated workspace. Compiled libraries retain their original generated constants. For a reported editor discrepancy, compare the library actually opened by the compiler, the editor and Make, together with its resolved path and digest. Compare mathematical behavior across hosts. Keep compiled plugins and Rocq objects outside synchronized sources, including private audit builds.

- `make -j8 trocq` builds the core and refreshes the live backend in `.trocq-dev/`.
- `make -j8 check-isolated` runs regressions against a private installation.
- `make -j8 integration` checks live module exports.
- `make -j8 all` builds the full development.
- `make -j8 check-kernel` checks the compiled project libraries in an independent Rocq kernel process.

Keep `Tests/Trocq/` independent of active mathematics. Refresh `Tests/Trocq/Frozen/` fixtures explicitly. Add `*_computes` examples for both directions. Use the kernel and Python audits to check assumptions, universes, and selected relations. For session discrepancies, inspect `ROCQPATH` and the installed backend.

## Documentation and publication

At the end of each assignment, update public mathematical interfaces, examples, attributions and build instructions in the repository. Describe the currently supported proof interfaces and one installation workflow for independent readers. Reconsider complete examples when new tactics or mathematical interfaces simplify the argument, and compile the code displayed in the guides. Keep personal environment procedures in the private vault. Maintain the corresponding Codex-authored HoTTM study notes in the registered default Obsidian vault. Use those notes for motivation, mathematical relationships, design decisions and reading guides. Check their declaration names, examples, source references, overview notes and internal links. Mark historical results with the revision they describe. Respect handwritten notes and keep private vault content outside Git.

Publish completed, verified assignments to the existing GitHub repository unless the user explicitly directs otherwise. Use the existing Git remote and default branch or the branch requested by the user. The following procedure applies when several machines share the repository.

1. Inspect the working tree, index, branch, upstream and remote. Fetch the remote branch. Identify the user's manual edits and other work in progress before editing.
2. Complete the mathematical changes, migrate downstream callers, update both documentation environments and run the relevant compilation, kernel and regression checks. Use a clean full build for foundational or project-wide revisions.
3. Review the complete working-tree and staged diffs, including new files. Check the author and committer identities when Git derives them from the machine. Use the project author’s public identity or verified GitHub noreply address for that commit. Stage only the verified assignment. Include manual revisions when the assignment explicitly incorporates them. Preserve unrelated work and its staging. Check for compiled artifacts, machine-specific paths, credentials, logs, scratch files and private reference material.
4. Commit the verified changes with a concise imperative subject naming the mathematical or implementation result. Fetch again and check ancestry before a normal fast-forward push. Integrate compatible remote work without rewriting published history, then recheck the combined revision. If competing edits need a mathematical decision, preserve both versions and report the conflict.
5. Verify the published branch tip. Report the changes, tests, commit hash and subject, GitHub link, push result, private notes maintained and any intentionally excluded work or obstacle to publication.
