# Proof General for HoTTM and Rocq

With Emacs 30, Proof General and Rocq available, add this directory to `load-path` and load `hottm-pg`. For example, from the root of a built HoTTM checkout, start a fresh editor in its development shell.

```sh
nix develop --command emacs -L "$PWD/Infra/emacs" -l hottm-pg
```

For an existing Emacs, add the absolute path of `Infra/emacs` to `load-path` in your init file and use `(require 'hottm-pg)`. Make the project's Rocq and Dune environment available to the script buffer. The default inherits Emacs's environment. A function on `hottm-pg-environment-hook` can set buffer-local `exec-path` and `process-environment` before Proof General's first Rocq probe. Keep `hottm-pg.el`, `hottm-pg-discovery.el` and the executable `hottm-pg-dune-top` together. Dune installs the editor bootstrap beside the compiled plugin in the local build directory. In a fresh checkout, run `nix develop --command make -j8 foundations` before starting a HoTTM proof. Emacs and Proof General are optional editor tools.

| In a Rocq script | Use |
| --- | --- |
| Explore and insert | `M-x hottm-pg-insert-name`, `M-x hottm-pg-insert-tactic` and `M-x hottm-pg-insert-command` read the active environment. [Examples and bindings](#discovery-and-insertion) |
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

## Discovery and insertion

Process an import or another command in the current script and wait for Proof General to finish. Move to the unprocessed part of the script. Invoke a command with `M-x` or bind it in `coq-mode-map`. For example, if `C-c C-a i` is free, the following gives **i**nsert a **n**ame, **t**actic or **c**ommand.

```elisp
(with-eval-after-load 'coq-mode
  (unless (lookup-key coq-mode-map (kbd "C-c C-a i"))
    (keymap-set coq-mode-map "C-c C-a i n" #'hottm-pg-insert-name)
    (keymap-set coq-mode-map "C-c C-a i t" #'hottm-pg-insert-tactic)
    (keymap-set coq-mode-map "C-c C-a i c" #'hottm-pg-insert-command)))
```

After `From HoTTM Require Import Foundation.`, try typing `Check ReflexiveRelation.wit`. Invoke the name command and choose `ReflexiveRelation.witness`. It replaces the partial name once. You supply the final period and decide when to process the sentence. `C-g` cancels without editing. A prefix argument (`C-u`) offers full paths in sessions with the editor plugin. A local hypothesis keeps its own spelling even when it shadows a global.

The tactic command offers, for example, `trocq_path` with an argument hint. It inserts the head or a simple unit application. Supply the remaining arguments yourself. Use `C-u` to include helper functions. Try the vernacular command after `Print Ass` to complete `Print Assumptions`. To add a command, annotate an existing one or choose different insertion text, customize `hottm-pg-command-entries`. A matching label takes precedence. Both properties are optional.

```elisp
(setq hottm-pg-command-entries
      '(("Prod Inductive" :annotation "Structure with generated predicates"
                         :insert "Prod Inductive ")
        ("Private definition" :insert "Local Definition ")))
```

### Reading the results

The three `completing-read` tables have categories `hottm-pg-name`, `hottm-pg-tactic` and `hottm-pg-command`. They work with Emacs completion alone. Vertico, Orderless, Consult, Embark and Marginalia are optional. For example, with Orderless, try `witness ReflexiveRelation` to compare the different reflexivity conditions.

Names show the first prose paragraph from the current project's `.rocq-documentation.el` when available, otherwise a type. A long telescope may collapse to `∏ …,`. Field types may omit the owner's repeated qualification. These are display abbreviations only. The faces `hottm-pg-kind`, `hottm-pg-signature` and `hottm-pg-origin` inherit the editor's theme. With Marginalia, `M-x marginalia-cycle` switches between this overview, the signature, the kind and origin, and plain candidates. The setting is independent for each category.

In the name minibuffer, `C-c ?` previews the full declaration using the same queries as Help. It follows the current Vertico candidate or an exact name in plain Emacs. The preview closes when you finish or cancel. An existing binding takes precedence. After insertion, use `hottm-pg-describe` or ElDoc for the complete type.

### What the prover exposes

- In a built HoTTM checkout, the Dune launcher loads the read-only `HoTTM.discovery` plugin into the script's own Rocq process. `Print HoTTM Names` uses Rocq's `Search.generic_search` before blacklist filtering. It visits the named context of the focused goal, section variables, constants, inductives and constructors, including generated fields, predicates and elimination schemes. Rocq's name table supplies the shortest unambiguous spelling and the full path. This covers named objects exposed by that traversal, not every notation, module alias, anonymous binder or inaccessible kernel object.
- Ordinary Rocq and sessions started without the plugin use `Search _`. The current search blacklist and printing settings apply. A repeated spelling triggers a targeted `Locate` to recover qualified alternatives. Types, kinds, paths and shadowed entries can be missing. Discovery never changes search options or starts a second prover.
- `Print Ltac Signatures`, `Print Ltac2 Signatures` and the active tactic grammars supply definitions and literal notation heads. The default view hides most non-tactic Ltac2 functions and some numbered helpers. A `PG hint` pairs a Proof General spelling with a matching live primitive. Identifier aliases can be absent from both signatures and grammar. Availability also depends on proof mode and local syntax.
- The vernacular grammar, printable forms, declaration tokens and boolean options supply command heads. A few composite forms such as `Local Notation`, `Prod Inductive` and `Univalence Definition` need additional rules. Proof General templates serve as a fallback for missing declaration grammar. Nested alternatives, punctuation-led syntax and arbitrary plugin parsers cannot be enumerated exhaustively. Argument hints summarize a production and do not enforce its grammar.

Discovery batches the queries and caches each category for the current process, script, processed boundary and Proof General command generation. Changing the proof, importing a library, retracting or restarting invalidates the snapshot. Filtering and annotation perform no prover queries. A busy queue or a state change during selection prevents insertion.

## Regression tests

The editor regressions use real Proof General processes and a built foundation. To run them from the repository root, set `PGDIR` to a Proof General installation containing `proof-general.el`.

```sh
nix develop --command emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l hottm-pg -l Tests/Emacs/hottm-pg-syntax-tests.el \
  -l Tests/Emacs/hottm-pg-documentation-tests.el -l Tests/Emacs/hottm-pg-session-tests.el \
  -l Tests/Emacs/hottm-pg-structure-tests.el -l Tests/Emacs/hottm-pg-eldoc-tests.el \
  -l Tests/Emacs/hottm-pg-discovery-tests.el \
  -f ert-run-tests-batch-and-exit
```
