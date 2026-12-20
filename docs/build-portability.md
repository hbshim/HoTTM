# Building HoTTM

Use Git and Nix with flakes and the `nix-command` feature enabled. From a fresh checkout, the same commands build the mathematical libraries, the plugins and the documentation examples.

```sh
git clone https://github.com/hbshim/HoTTM.git
cd HoTTM
nix develop
make -j8 all integration
```

The lockfile selects Rocq 9.1.1, Rocq-Elpi, OCaml, Dune, the native compiler and the build utilities. Trocq is vendored with the project. For an independent build of its backend and regression fixtures, run `make -j8 check-isolated` in the development shell. [Pinned inputs](../flake.lock) · [Development shell](../flake.nix) · [Trocq build](trocq-architecture.md)

## Editing a proof

Start a Rocq-aware editor in the development shell. The shell sets the Rocq and Findlib search paths and the Dune build directory. Proof General's [HoTTM integration](../Infra/emacs/README.md#continuing-a-hottm-proof) prepares dependencies on first use. For a command-line session in the context of a file, use

```sh
make -j8 file HOTTM_FILE=Mathematics/MapRelations.v
dune rocq top Mathematics/MapRelations.v
```

A fresh Dune toplevel rebuilds edited native plugins through their Findlib package metadata. Restart an open prover after an OCaml edit. Before invoking a bare `rocq c` or `rocq repl` after such an edit, run `dune build HoTTM.install` or the usual Make build. In the development shell, `ocamlfind query HoTTM.predicates` should resolve to `$DUNE_BUILD_DIR/install/default/lib/HoTTM/predicates`. The live predicate check declares new structures through the same Dune toplevel used by editors. [Predicate check](../Tests/Integration/LivePredicates.v)

## Incremental and clean builds

Make stores compiled objects and generated Makefiles in a local cache for each checkout. Dune tracks the mathematical source dependencies. Before reusing Trocq, the build checks the compiled foundation, the installation contents and the libraries loaded by the bridge. Concurrent invocations of Make share the checkout’s build lock. [Build driver](../tools/live-build.py)

Use `make -j8 file HOTTM_FILE=path/to/Script.v` for one object and its prerequisites. The native plugin installation is shared. A target in the bootstrap prefix through `Foundation/Equivalence.v` builds against its own prerequisites, with an empty Trocq theory directory on its load path. This also permits opening an unfinished bootstrap proof. A later target checks the compiled prefix and Trocq installation. Changes to the prefix can require rebuilding Trocq. A new installation verifies the bootstrap once more with the installed theory path. A numeric Make job limit also sets Dune's parallelism. The recursive Trocq build inherits Make's jobserver.

The editor uses `make -j8 rocq-deps HOTTM_FILE=path/to/Script.v` to prepare an unfinished script. Dune computes its toplevel arguments and dependencies, and the guard returns the verified object and plugin identities to Emacs. Use `make -j8 foundations` for the cumulative foundation or `make -j8 all` for all consumers.

Run `python3 Tests/Integration/check-file-build.py` in the development shell to exercise file builds, cache repair, locking, and changes to the bootstrap and Trocq in temporary source and build directories. [File build regression](../Tests/Integration/check-file-build.py)

To verify the current sources independently, leave the ordinary cache in place and build into an empty directory. Run this from the repository root.

```sh
export HOTTM_BUILD_ROOT="$(mktemp -d)"
nix develop --command make -j8 foundations all integration check-kernel
nix develop --command dune runtest --force
nix develop --command make -j8 check-isolated
unset HOTTM_BUILD_ROOT
```

Share source files and the lockfile across checkouts. Each machine builds its own Rocq objects and native plugins. Keep any `HOTTM_BUILD_ROOT` override on local storage outside the source tree. To locate a checkout’s ordinary cache, run `nix develop --command python3 tools/live-build.py --print-build-root`.

The integration target exercises the native modular arithmetic and finite tuple examples. The four original Mathematical Components case studies are preserved as upstream references. HoTTM’s verification environment builds their native counterparts using the pinned foundation. [Mathematical applications](../Tests/Integration/ModularTransfer.v)

For routine mathematical work, naming changes and documentation, verify the affected sources, examples and downstream clients locally. Use the incremental build when it covers the change. Substantial foundational or implementation revisions warrant a clean local build of the exact integrated tree.

Request a Linux build for significant changes to the build system, Nix environment, native plugins or external dependencies, or at a release milestone. Use **Run workflow** on the chosen ref or deliberately push a `verify/candidate-*` branch. Ordinary publication to `main` uses local verification. The Linux job checks the exact commit in an empty checkout with a fresh cache, runs the kernel checks and exercises the isolated Trocq installation. [Linux verification](../.github/workflows/verify-linux.yml) · [Kernel check](../Tests/Integration/check-libraries.py)

## Troubleshooting

- A missing declaration after a source edit also merits a source check. Verify the defining module and its consumers are from the same revision. A fresh build reproduces a removed name even if a previous checkout compiled.
- If Dune reports a split external-theory path, choose a machine-local `HOTTM_BUILD_ROOT` without spaces. The source checkout itself may contain spaces.
- The flake exposes shells where the locked packages provide a native OCaml compiler, Findlib and Rocq-Elpi. On systems without a shell, `nix develop` reports the missing platform output. For an independently provisioned compatible toolchain, Make accepts `TROCQ_BUILD_ROCQPATH` and `TROCQ_BUILD_OCAMLPATH` for the external Rocq and Findlib installations. [Makefile](../Makefile)

The independent kernel check also compiles the maintained Trocq examples in a temporary directory and checks foreign references in types, transparent bodies and opaque proofs. [Dependency inventory](external-dependencies.md)
