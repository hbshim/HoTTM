# Proof General for HoTTM and Rocq

With Emacs 30, Proof General and Rocq available, add this directory to `load-path` and load `hottm-pg`. For example, from the root of a built HoTTM checkout, start a fresh editor in its development shell.

```sh
nix develop --command emacs -L "$PWD/Infra/emacs" -l hottm-pg
```

For an existing Emacs, add the absolute path of `Infra/emacs` to `load-path` in your init file and use `(require 'hottm-pg)`. Make the project's Rocq and Dune environment available to the script buffer. The default inherits Emacs's environment. A function on `hottm-pg-environment-hook` can set buffer-local `exec-path` and `process-environment` before Proof General's first Rocq probe. Keep the Lisp files beside the executable `hottm-pg-dune-top`. Starting a HoTTM proof prepares its dependencies, including the editor plugin, in the checkout's machine-local build directory. Emacs and Proof General are optional editor tools.

| In a Rocq script | Use |
| --- | --- |
| Explore and insert | `M-x hottm-pg-insert-name`, `M-x hottm-pg-insert-tactic` and `M-x hottm-pg-insert-command` read the active environment. [Examples and bindings](#discovery-and-insertion) |
| Read an explicit proof | Run `M-x hottm-pg-insert-readable-proof` on an unprocessed proof or its declaration. [Reading copies](#reading-copies) |
| Inspect a type | Process the declaration or import and pause on its name. ElDoc asks the active prover, including for hypotheses, constructors, eliminators, generated predicates and projections. `M-x eldoc-doc-buffer` shows the complete type. |
| Construct a structure | `M-x hottm-pg-insert-structure` offers the structures with assignable fields in the live environment. For a supported structure it inserts `Owner.literal` followed by short field labels and ordinary holes. For an ordinary Rocq record it uses the native qualified labels. |
| Inspect a declaration or visit its source | `M-x hottm-pg-describe` selects a Help window with the type, definition, source link and project references. `M-x hottm-pg-edit-documentation` edits the declaring project's entry in `.rocq-documentation.el`. |
| Review a rename | `M-x hottm-pg-rename` asks about individual source occurrences and respects processed script regions. |
| Compile or replay | `M-x hottm-pg-compile` saves and builds the current file. `M-x hottm-pg-restart-and-replay` restarts Rocq at the previous processed boundary. A prefix argument replays to point. |

In the selected Help window, `q` quits and returns to the requesting proof window at its original position. `C-x 0` deletes the Help window. Use `l` and `r` for saved declarations, `g` to ask the active prover again, and `TAB`, `S-TAB` and `RET` for links. `s` visits verified Rocq source. `C-c C-c` follows a button or describes the Rocq identifier at point in the originating proof environment. ElDoc and background queries preserve focus.

For a bundled proposition the structure command inserts `HProp.literal {| carrier := _; witness := _ |}`. Rocq supplies the fields in declaration order.

In a literal such as `S.literal {| type := A; relation := R; witness := _ |}`, the label and its hole can show the expected type `∏ x : A, R x x`. Rocq checks a named hole using the fields already supplied in the current proof context. An unresolved dependency, a new source-level binder, or a field expression outside the supported term syntax gives the general projection signature. Earlier script text is read against the currently processed environment. ElDoc sends idle lookups through Proof General’s command queue and preserves Rocq's notation, line breaks and printing settings. The default echo display allows three lines. Set the standard buffer-local `eldoc-echo-area-use-multiline-p` to change it. [Emacs ElDoc](https://www.gnu.org/software/emacs/manual/html_node/emacs/Programming-Language-Doc.html)

Proof General sends `rewrite p.` as an ordinary Rocq command. In HoTTM, process the foundational import to select synthetic equality substitution. The goal buffer then shows the rewritten goal or hypotheses. The same editor also serves ordinary Rocq projects with their own proof environment. [Substitution and transfer](../../docs/trocq-tutorial.md)

Dune projects use `dune rocq top` with the visited file's flags and plugins. Standalone scripts use the Rocq selected by Proof General. `hottm-pg-syntax` defaults to enabling HoTTM vernacular highlighting and constructor indentation inside HoTTM checkouts. Use `M-x hottm-pg-setup-syntax` in an external client, or customize the group `hottm-pg` to change syntax roles, declaration weight, and the directories ignored during renaming. [Higher inductive declarations](../../docs/higher-inductives.md) · [Trocq tutorial](../../docs/trocq-tutorial.md)

### Reading copies

Put point in a named definition or theorem and run `M-x hottm-pg-insert-readable-proof`. The command reads the current buffer, including unsaved edits. It inserts an ordinary comment above `Proof.` or the first tactic. For a direct definition the copy includes the binders and body and goes before the attached documentation and attributes. For example, `exact (@refl@{u} A x).` appears as `exact (@refl A x).` in the comment. Keep the original for checking. Fresh universe instances can change whether a term checks.

Run the command again to refresh. The short checksum in the comment protects manual edits. If it reports a change, move your version away or remove it before regenerating. An unchanged copy costs no undo step. Undo once to reverse an insertion or replacement, and save when ready. The command adds no binding and uses no running prover or reference build.

The local scanner recognizes ordinary single declarations, attached `name@{…}` annotations and scripts ending in `Qed.` or `Defined.`. It does not typecheck proofs. Use a widened, writable buffer and wait for the proof queue. Retract the whole declaration yourself or use a copy if it is protected. Incomplete boundaries, ambiguous syntax, unsafe comment delimiters and unsupported commands can prevent insertion.

### Continuing a HoTTM proof

Use the usual Proof General **Compile** operation to save the visited source and build its object. Processing a command also works in an unfinished script. At startup, the build guard asks Dune to prepare the dependencies for that script's toplevel. At the next proof advance, and when an editor compilation finishes, the active script checks for changed sources and compiled libraries. A busy proof queue retains control until its next idle boundary. [Build targets](../../docs/build-portability.md#incremental-and-clean-builds)

With the local Rocq edition of PG, interactive step, advance to point and process buffer prepare cold or changed dependencies in a subprocess. See `*HoTTM preparation*` for progress and failures. Press `C-c C-c` to cancel submission. A build that owns the lock can finish safely. Its cancelled request cannot advance the proof. An edit, changed session, different selected script or stale dependency record also requires a new request. Programmatic calls can still prepare synchronously.

Each checkout keeps one Python process for status queries. Each request samples current inputs and products under the existing build lock. A missing or malformed reply stops submission. Repeat the command to start a new process. Long Rocq commands and replay can still take time.

Set `hottm-pg-hints` to nil before opening a script to skip ElDoc and native discovery startup. Optional observer errors disable hints in that shell. The script queue still owns errors, goals and acknowledgments.

Auto Revert refreshes inactive clean buffers. An active proof can accept a changed suffix in place. If a processed command changes, Proof General retracts to before that command. The editor tries to replay to a unique matching command in the same proof. When the enclosing goal statement changed, it leaves the last unambiguous boundary available for inspection. If the source changed after Proof General parsed the next group of commands, press the same processing key again to parse the refreshed text.

A changed loaded library or native plugin, a changed toolchain, or different Dune toplevel arguments can require a fresh Rocq process. Replay uses Proof General's usual queue. A proof error leaves the accepted prefix and the diagnostic available. Use `M-x diff-buffer-with-file` to inspect conflicting disk and buffer edits. Save an edited import before asking Dune to prepare it. Dependency build errors appear in `*HoTTM dependencies*`. After correcting the problem, repeat Compile or advance the proof. An Emacs started with an inherited environment needs the updated development shell when the flake changes. A configured environment hook can import it in place.

## Acting on a Rocq term or declaration

When Embark is installed, `C-;` in `coq-mode` runs `embark-act`. Cycle with Embark's usual cycle key to move from an identifier to enclosing terms, then to a declaration or another editor target. A selection takes priority. For example, inside `Check (S (S M.φ)).`, the name is `M.φ`, and the two applications are separate targets. The last period ends the sentence.

| Target | Actions |
| --- | --- |
| Identifier | `p` Print, `a` About, `h` Help, `g` visit source, `d` edit project documentation, plus the term actions |
| Term | `RET` or `c` Check, `C` Compute, `e` Eval cbv in, `s` Search |
| Named declaration | `p` process through the last complete command, `r` retract to before the header, `n` move to the next declaration |
| Completed declaration | Also `a` About, `c` Check and `C` Compute on the object after processing |

Inspection uses the active Proof General process at its accepted boundary. Answers appear in the echo area and remain in `*Rocq Inspection*`. Help and source navigation open their own destinations. Only processing and retraction change the proof boundary. For an unfinished proof, processing stops at its last complete command. A declaration inspection requires a unique source match for the current binding. Use explicit identifiers for mutual, anonymous, generated or nonstandard declarations.

The finder recognizes balanced parentheses and the whole argument of a small set of commands, including `Check`, `Compute`, `Eval cbv in`, `exact`, `apply`, `refine` and simple `Definition x := …` bodies. Select an unparenthesized subterm to specify its extent. Comments, strings, tactic quotations and sentence breaks are excluded from query fragments. An extension can add selection-specific keys to `hottm-pg-region-map`. Embark's other targets remain available.

## Inherited fields

For alternatives, `M-x hottm-pg-insert-structure` reads the active prover’s `Print Prod Constructors.` inventory. Choose `Walk.step` to insert the constructor literal, or `Walk.step.Data` to construct its record of arguments with qualified field names. A nullary choice inserts `Ticket.none.literal` without a field block. `Print Structure Walk.step.` describes its stored arguments and reconstructed parents. Name completion exposes the checked projections, predicates, completions, admissibilities and transport functions. [Constructor examples](../../docs/ProdInductive.md#alternatives-and-indexed-families)

Use `C-u M-x hottm-pg-insert-structure` in the unprocessed part of a `Structure`. After a parent field name such as `quiver`, select a registered record and the command inserts `(Obj; Hom) :> QuiverH`. Add any required parameters. If you already have `:> QuiverH`, put point immediately before it to insert just the list. Without a prefix the command still constructs a literal.

Inside `quiver (Vertex ::= Obj;) :> QuiverH`, the same prefix command appends `Hom`. It keeps existing entries, comments and renames in place. A complete list is left alone. An unknown or repeated source stops insertion. Use a closed list and a named parent already known to the running prover. The editor reads the public labels of the parent and leaves the application and any field-level `where` clause to Rocq.

Inside the list, explicit completion at point or `M-x hottm-pg-insert-name` offers the inherited names still available. For example, after `edge := H` selecting `Hom` leaves `edge := Hom`. The [field naming guide](../../docs/derive-predicates.md#naming-and-finding-inherited-fields) explains local aliases, public renames and the `Print Structure` query.

## Discovery and insertion

Process an import or another command in the current script and wait for Proof General to finish. Move to the unprocessed part of the script. Invoke a command with `M-x` or bind it in `coq-mode-map`. For example, if `C-c C-a i` is free, the following gives **i**nsert a **n**ame, **t**actic or **c**ommand.

```elisp
(with-eval-after-load 'coq-mode
  (unless (lookup-key coq-mode-map (kbd "C-c C-a i"))
    (keymap-set coq-mode-map "C-c C-a i n" #'hottm-pg-insert-name)
    (keymap-set coq-mode-map "C-c C-a i t" #'hottm-pg-insert-tactic)
    (keymap-set coq-mode-map "C-c C-a i c" #'hottm-pg-insert-command)))
```

After `From HoTTM Require Import Foundation.`, type `unfold ` and use `M-x hottm-pg-insert-name` to choose `QuiverH.Hom`. The result is `unfold QuiverH.Hom`. A prefix argument (`C-u`) offers full paths in sessions with the editor plugin. `C-g` cancels the minibuffer without editing.

The minibuffer, built-in completion and Corfu insert the spelling you select exactly once. Acceptance sends no query to Rocq and leaves the spelling alone even if a local binder or notation shadows it. You can insert names in tactic arguments, unfinished expressions and later unprocessed commands. You decide when to check or process the text.

The tactic command offers, for example, `trocq_path` with an argument hint. It inserts the head or a simple unit application. Supply the remaining arguments yourself. Use `C-u` to include helper functions. Try the vernacular command after `Print Ass` to complete `Print Assumptions`. To add a command, annotate an existing one or choose different insertion text, customize `hottm-pg-command-entries`. A matching label takes precedence. Both properties are optional.

```elisp
(setq hottm-pg-command-entries
      '(("Structure" :annotation "Structure with generated predicates"
                         :insert "Structure ")
        ("Private definition" :insert "Local Definition ")))
```

### Completion at point

Place point just before the final period in `unfold QuiverH.Ho.` and run `completion-at-point` (usually `M-TAB`). Choosing `QuiverH.Hom` gives `unfold QuiverH.Hom.`. In ordinary Rocq try a local hypothesis or a qualified name from an imported module. The field includes the qualifiers and the remaining identifier text after point. A dot immediately before point must begin a known qualification. Punctuation and text after the field stay in place. Use ordinary undo to reverse the edit.

Names use one table for the minibuffer and completion at point. The category is `hottm-pg-name`. Type and declaration information use the standard annotation and affixation metadata. No frontend package is required. Here is one optional configuration for Orderless, Corfu and on-demand information about the selected candidate.

```elisp
(with-eval-after-load 'orderless
  (setf (alist-get 'styles (alist-get 'hottm-pg-name completion-category-overrides))
        '(orderless basic)))
(with-eval-after-load 'corfu
  (add-hook 'coq-mode-hook #'corfu-mode)
  (when (require 'corfu-popupinfo nil t)
    (setq corfu-popupinfo-delay nil)
    (corfu-popupinfo-mode 1)))
```

Load the desired packages before opening a script. Use `M-t` in Corfu to toggle the preview. The popup uses the same Help text as the minibuffer. This provider responds to explicit completion only. Corfu's automatic probes can still consult other providers.

Each new interaction requests the current environment. Filtering reuses the snapshot. The plugin supplies missing types in one batch for a visible group, up to the frame height. Large unfiltered lists initially show declaration kinds. Ordinary Rocq uses the signatures returned by Search. After a prover command, direct shell input, a retraction or a restart, reopen completion to refresh the choices and previews.

Read-only and processed text remain protected. If the target changes while discovery or a minibuffer read is in progress, invoke completion again at the intended position.

### Reading the results

The three `completing-read` tables have categories `hottm-pg-name`, `hottm-pg-tactic` and `hottm-pg-command`. They work with Emacs completion alone. Vertico, Orderless, Consult, Embark and Marginalia are optional. For example, with Orderless, try `witness ReflexiveRelation` to compare the different reflexivity conditions.

For example, after importing `HoTTM.Foundation`, type `PtEq.un` or `PointwiseEquality.un` to complete `unit`. The full declaration is `HoTTM.Foundation.PointwiseEquality.PointwiseEquality.unit`. Search for `pointwise_equality` to find the relation. The spelling `pt_eq` is a parsing abbreviation and has no separate declaration.

Names show the first prose paragraph from the current project's `.rocq-documentation.el` when available, otherwise a type. A long telescope may collapse to `∏ …,`. Field types may omit the owner's repeated qualification. These are display abbreviations only. The faces `hottm-pg-kind`, `hottm-pg-signature` and `hottm-pg-origin` inherit the editor's theme. With Marginalia, `M-x marginalia-cycle` switches between this overview, the signature, the kind and origin, and plain candidates. The setting is independent for each category.

In the name minibuffer, `C-c ?` previews the full declaration using the same queries as Help. It follows the current Vertico candidate or an exact name in plain Emacs. The preview closes when you finish or cancel. An existing binding takes precedence. A preview can be unavailable in an unfinished expression or tactic. You can still insert the name. After insertion, use `hottm-pg-describe` or ElDoc for the complete type, or `hottm-pg-check` to check an expression explicitly.

### What the prover exposes

- In a built HoTTM checkout, PG requests the read-only `HoTTM.discovery` plugin after the first Rocq prompt using the normal invisible command queue. `HoTTMInventory` and the diagnostic `Print HoTTM Names` use Rocq's `Search.generic_search` before blacklist filtering. It visits the named context of the focused goal, section variables, constants, inductives and constructors, including generated fields, predicates and elimination schemes. Rocq's name table supplies the shortest unambiguous spelling and the full path. The inventory also offers `EqQvr`, `EqCat` and `EqGrpd` when they resolve to `EqualityQuiver`, `EqualityCategory` and `EqualityGroupoid`, respectively. A local binding takes precedence. `HoTTMTypes` reads types by declaration identity. Optional declaration previews use `HoTTMVerify` to identify the intended reference in context. Notations, aliases, anonymous binders and inaccessible kernel objects may be absent.
- Ordinary Rocq and sessions started without the plugin use `Search _`. The current search blacklist and printing settings apply. A repeated spelling triggers a targeted `Locate` to recover qualified alternatives. A qualified prefix can trigger one additional module search. Optional previews use `About` and a read-only `Check` with stock term quotation and comparison. Missing types, hidden names, disabled syntax and unresolved implicits can limit the information displayed. Discovery never changes search options or starts a second prover.
- `Print Ltac Signatures`, `Print Ltac2 Signatures` and the active tactic grammars supply definitions and literal notation heads. The default view hides most non-tactic Ltac2 functions and some numbered helpers. A `PG hint` pairs a Proof General spelling with a matching live primitive. Identifier aliases can be absent from both signatures and grammar. Availability also depends on proof mode and local syntax.
- The vernacular grammar, printable forms, declaration tokens and boolean options supply command heads. A few composite forms such as `Local Notation`, `Structure` and `Univalence Definition` need additional rules. Proof General templates serve as a fallback for missing declaration grammar. Nested alternatives, punctuation-led syntax and arbitrary plugin parsers cannot be enumerated exhaustively. Argument hints summarize a production and do not enforce its grammar.

Inspection and completion refuse a busy or inactive Proof General session. They never insert a query into the script. The three plugin queries run in the same proof process and check the request identifier, row count and payload digest on return.

## Regression tests

The editor regressions use real Proof General processes and a built foundation. To run them from the repository root, set `PGDIR` to a Proof General installation containing `proof-general.el`.

```sh
nix develop --command emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l hottm-pg -l Tests/Emacs/hottm-pg-syntax-tests.el -l Tests/Emacs/hottm-pg-readable-tests.el \
  -l Tests/Emacs/hottm-pg-documentation-tests.el -l Tests/Emacs/hottm-pg-session-tests.el \
  -l Tests/Emacs/hottm-pg-structure-tests.el -l Tests/Emacs/hottm-pg-eldoc-tests.el \
  -L Tests/Emacs -l hottm-pg-discovery-tests -l hottm-pg-completion-tests \
  -f ert-run-tests-batch-and-exit
```

Add the installed directories for Embark, Corfu (including its extensions), Orderless, Vertico and their dependencies with `-L` to exercise the optional frontends. The batch tests check Corfu filtering, formatting, documentation and acceptance without creating a graphical child frame.

### Guard and preparation tests

Run the following in separate disposable checkouts with their own external
build directories and no active editor or other build. They change sources,
products and plugin inputs during the tests.

```sh
python3 -B Tests/Emacs/check-editor-status.py
HOTTM_PG_TEST_ROOT="$PWD" emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l Tests/Emacs/hottm-pg-preparation-tests.el -f ert-run-tests-batch-and-exit
HOTTM_PG_TEST_ROOT="$PWD" emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l Tests/Emacs/hottm-pg-guard-tests.el -f ert-run-tests-batch-and-exit
HOTTM_PG_TEST_ROOT="$PWD" emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l Tests/Emacs/hottm-pg-native-tests.el -f ert-run-tests-batch-and-exit
```

The [native replay](../../Tests/Emacs/hottm-pg-native-tests.el) opens a new file in
the disposable checkout. Proof General checks a generated transfer graph, a proof
ending in `Defined.`, preview and selection of a named relation, judgmental
computation and a graph HIT with a seam. It restarts Rocq and checks the accepted
position, loaded libraries, native plugins and generated names again. It tests
the restart decision with a copy of the build record for a previous backend or
a changed transfer plugin.
This starts a separate batch session. It never connects to a running Emacs server.

### Scoped declaration language

[Language](../../Mathematics/Language.v) enables the short declaration commands
in the prover. The editor recognizes `Structure`, `Inductive?`, grouped
alternatives and predicative bundle levels including `0`. Fontification does not
activate an import. The [batch replay](../../Tests/Emacs/hottm-pg-native-tests.el)
checks an equality field, a generated equality and an inferred proposition
in the same script as native transfer and higher cells. It checks the accepted
position, plugin inventory and absence of external theories again after restart.
[Examples and limits](../../docs/declaration-language.md)
