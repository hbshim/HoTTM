# Proof General for HoTTM and Rocq

With Emacs 30, Proof General and Rocq available, add this directory to `load-path` and load `hottm-pg`. For example, from the root of a built HoTTM checkout, start a fresh editor in its development shell.

```sh
nix develop --command emacs -L "$PWD/Infra/emacs" -l hottm-pg
```

For an existing Emacs, add the absolute path of `Infra/emacs` to `load-path` in your init file and use `(require 'hottm-pg)`. Make the project's Rocq and Dune environment available to the script buffer. The default inherits Emacs's environment. A function on `hottm-pg-environment-hook` can set buffer-local `exec-path` and `process-environment` before Proof General's first Rocq probe. Keep the executable `hottm-pg-dune-top` next to the Lisp file. Emacs and Proof General are optional editor tools.

| In a Rocq script | Use |
| --- | --- |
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

The editor regressions use real Proof General processes and a built foundation. To run them from the repository root, set `PGDIR` to a Proof General installation containing `proof-general.el`.

```sh
nix develop --command emacs -Q --batch -L "$PGDIR" -L Infra/emacs \
  -l hottm-pg -l Tests/Emacs/hottm-pg-syntax-tests.el \
  -l Tests/Emacs/hottm-pg-documentation-tests.el -l Tests/Emacs/hottm-pg-session-tests.el \
  -l Tests/Emacs/hottm-pg-structure-tests.el -l Tests/Emacs/hottm-pg-eldoc-tests.el \
  -f ert-run-tests-batch-and-exit
```
