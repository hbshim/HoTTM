# Reading HoTTM in Obsidian

From a HoTTM checkout, point the generator at an existing vault. The first run builds the project and reads the tracked mathematical sources with the pinned Rocq compiler.

```sh
nix develop --command python3 tools/mathematical-reference/generate.py --vault "/path/to/vault" --install-css
```

Open **HoTTM Reference/Index** in Reading view. The index starts with the sequence in [Foundation/Dependencies.md](../Foundation/Dependencies.md). Arithmetic and algebra, general topology, other mathematics, Trocq, examples and test libraries follow. The four historical Mathematical Components examples have source links. Their external libraries are outside the project toolchain.

**Reading a declaration.** The primary display preserves the author's notation, binder layout and explicit universes. Rocq supplies the discharged type, including section parameters and implicit binders. Fields, constructors, generated predicates, eliminators and computation rules have independent targets. Definitions made in proof mode expose their elaborated bodies. Theorems and lemmas have statements only. Long terms open on separate pages. Large exported universe contexts are linked UTF-8 attachments. Each source link identifies the Git revision and the command responsible for the declaration, including commands that generate whole modules.

**Review and annotation.** Follow **Annotate** to create an ordinary Markdown note. Use Obsidian's backlinks to return to its declaration. The optional diagrams contain editable `tikz` blocks for TikZJax. A personal copy can live in an annotation. Selected declarations also link to conventional mathematical literature. The scoped stylesheet applies only to declaration callouts on the generated pages.

**Updating.** Repeat the command after a mathematical revision has been committed. **Changes** lists new declarations, changed exported signatures, moves and unresolved associations. The comparison uses the printed exported type and universe context, so a change of notation can also appear here. Qualified names retain their annotation addresses. The **Renamed declarations** index links former names to their current entries. Recorded changes in the [declaration migration table](declaration-renames.tsv) carry those addresses forward, including moves between source files. Retired module aliases and parsing abbreviations keep their own annotation links beside their canonical declarations. A unique matching signature and definition can recover an association after a rename in the same file or a move with the same name. Review uncertain matches explicitly:

```sh
nix develop --command python3 tools/mathematical-reference/generate.py --vault "/path/to/vault" \
  --rename 'HoTTM.OldModule.old_name=HoTTM.NewModule.new_name'
```

The generator never writes annotation files. It retains links from former declaration locations and checks generated pages for edits before replacing them. Keep the hidden manifest with the reference when moving or backing up the vault. The compiled extraction cache lives beside the machine-local Dune build. A fresh mathematical tree, reader or toolchain selects a fresh cache. The reading copy can be used offline. GitHub source links require the selected commit to be published.

The extractor observes Rocq's parsed commands in disposable copies and reads each library after section discharge. Source references come from Rocq's globalization ranges. Rocq's term printer supplies generated signatures and their global names. Unresolved source names are listed for review. The generator leaves mathematical sources untouched. [Reader and update command](../tools/mathematical-reference/)
