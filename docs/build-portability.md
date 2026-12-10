# Building HoTTM across machines

After the sources have synchronized, run the ordinary build at the checkout root. Make uses the active sources and the current machine's compiled libraries. After the build, open the proof in Proof General.

```sh
nix develop --command make -j8 all
nix develop --command make -j8 integration
nix develop --command make -j8 check-isolated
```

The first build on a machine populates its cache. Subsequent builds reuse compatible products and compile changes from the synced sources. Integration exercises the live mathematical interfaces. The isolated suite deliberately rebuilds its frozen fixtures and vendored backend in a private directory and prints the path to its kernel and universe reports. Concurrent Make invocations for the same local checkout share a lock.

## Local build directories

The flake and Make use the same selector. It places the Dune tree, native plugins, Trocq installation, locks and regression reports under `$XDG_CACHE_HOME/hottm/<checkout-id>`, with `~/.cache` as the default cache base. The ID is derived from the physical checkout path, so a second clone has a separate cache and symlink aliases of the same checkout share one. Each computer uses its own disk even when the printed paths are identical. If you customize `XDG_CACHE_HOME`, use the same local directory for the terminal and editor. [Dune build directories](https://dune.readthedocs.io/en/stable/usage.html#custom-build-directory)

To print this checkout's selected directory, run

```sh
nix develop --command python3 tools/live-build.py --print-build-root
```

Earlier versions wrote generated directories directly in the checkout. The current Make and editor load paths use the local cache. Existing checkout artifacts can be kept as historical files.

## Toolchain

The flake selects Rocq 9.1.1, its OCaml 4.14.4 package set, Rocq-Elpi 3.4.0, Elpi 3.7.1 and Dune 3.23.1. It includes Findlib, GNU Make, a shell, the core, find, text and comparison utilities, rsync, Python and filelock. Nixpkgs selects the C compiler, assembler, linker, archiver and archive indexer for the host. Its default Apple SDK is an explicit Darwin input. The mathematical sources and plugins have no SDK selection code. The comparison environment is `nix develop .#elpi351`. The optional `interactive` shell adds utop, odoc and Merlin. Codex is an independent editor tool and can be launched separately on platforms where Nixpkgs packages it.

On the M1 Mac mini the selected native tools were Clang/LLVM 21.1.8 and ld64 956.6 with SDK 14.4 from the Nix store. OCaml's configuration contains an absolute assembler driver inside the Nix store and calls `ar` and `clang` by name. The former shell resolved those names to Apple's developer shims. When macOS loads the resulting Mach-O code it uses its kernel, `/usr/lib/dyld` and `/usr/lib/libSystem.B.dylib`. OCaml's Unix process APIs can also use the operating system's `/bin/sh`. The test scripts run through the shell on the provisioned search path. The Nix SDK supplies the development headers and link-time libraries. [Nixpkgs Darwin notes](https://nixos.org/manual/nixpkgs/stable/#sec-darwin)

## Build inputs and products

| Location | Compatibility and recovery |
| --- | --- |
| Local `_build-local/` | Dune's native objects, copied sources, install links and rule database. Make rereads file digests to catch source edits with preserved timestamps and refreshes the rule database if a recorded product is missing or modified. |
| Local `.trocq-dev/` | The backend manifest covers the recipe, toolchain identity, compiled foundations, vendor inputs and installed files. A fresh Rocq process loads Elpi and the Trocq libraries used by Bridge before reuse and before a replacement is installed. |
| Local `_build-trocq/` | The build lock and manifest, a checksum-verified backup of Dune's rule database, backend staging and isolated-test reports. A failed isolated run retains its workspace for inspection. |
| Checkout `vendor/trocq/` | The normal build reads the working vendor sources and Make inputs. Staging excludes old proof objects and generated Makefiles, whose rules contain absolute tool paths and omit installed Elpi libraries from their prerequisites. |
| Checkout `_build/` | This project contains a historical Dune tree with Git-tracked files. Make and Proof General resolve current artifacts in the local cache. |

The default identity comes from the realized Nix store paths and their dependencies. The guard also checks resolved executable paths and build settings. A change of hostname alone causes no rebuild. A changed toolchain refreshes the live Dune tree and the backend when needed. A change in the installed backend's proof objects or Elpi code makes Dune reconsider its consumers. Vendor rebuilds operate on the backend as a unit because Rocq's generated dependency graph does not capture every installed library and transitive Elpi input. Historical reports can stay synchronized. [Build guard](../tools/live-build.py) · [Build targets](../Makefile)

The M4 MacBook Air and M1 Mac mini had the same lockfile, byte-identical Rocq-Elpi 3.4.0 derivations and the same input-addressed output path. Nix derives this kind of path from the build recipe. The two local builds registered different content hashes for the package, and each passed `nix-store --verify-path`. Rebuilding the package with `nix-build --check` on the mini also produced different output. [Nix input-addressed outputs](https://nix.dev/manual/nix/2.32/store/derivation/outputs/input-address)

Each installed `elpi.vo` contained 23 references to Elpi source files under its own temporary Nix build directory. These paths are in the serialized library segment that Rocq fingerprints when checking imports. On the mini, changing only the directory name of identical Elpi sources changed that fingerprint. When both Macs recompiled `elpi.v` with the sources at the same immutable store path, the resulting objects matched byte for byte (SHA-256 `96e1dbe15ea566838a7a05936b85a4266aac4f278e08458ef70925deabf7f71d`). [Rocq 9.1.1 library loader](https://github.com/rocq-prover/rocq/blob/V9.1.1/vernac/library.ml)

The Air's Elpi kernel digest was `c5a9f69b19781c95bd4ef2b42da14bdc` and the mini's was `1826793a830f9cf7cb218312bb82a70f`. In the former layout, Dropbox delivered the sender's Trocq object intact and its Elpi requirement caused the receiver to rebuild. Each host now retains the Trocq compiled against its own Elpi. The import check still handles an actual library change at the same path. The isolated suite reproduces that case while keeping the installed manifest intact. [Handoff regression](../Tests/Trocq/check-backend-handoff.py)

Native plugins contain platform machine code. Some Trocq objects retain physical Elpi source locations, and Dune metadata records absolute paths to executables and libraries. The isolated suite loads its compiled objects after installation. These details explain the separate compatibility checks for the live tree and the installed backend.

## Editor sessions

On the two tested Macs the user's `coq-mode-hook` calls `my-nix-env` when opening a proof. For other editor setups, start the prover with the checkout's development environment. Restart an existing prover when changing toolchains or migrating its build location. The flake sets `DUNE_BUILD_DIR` to the local Dune tree, `TROCQ_PREFIX` to the local backend, and the Rocq and Findlib search paths to the corresponding libraries. The empty legacy `COQPATH` clears old settings in editors that import exported variables.

In the live Air → mini → Air handoff, fresh Proof General sessions used `dune rocq top` to process the entire revised `Foundation/Logic.v` and check `sigma_is_prop` and the bridge's `id_to_param`. Each receiving build preserved the hashes and modification times of all 61 measured proof objects and native products. In a separate shared checkout, both machines saw the other's edit to a proof. Returning to the mini recompiled precisely that proof object.

To inspect resolution in the running prover, evaluate the following commands. Elpi should resolve in the selected toolchain, Trocq under `$TROCQ_PREFIX`, and the HoTTM libraries under `$DUNE_BUILD_DIR/default`. The integration recipe gives the corresponding logical root mappings. [Integration invocation](../Makefile)

```rocq
Locate Library elpi.elpi.
Locate Library Trocq.generic.Trocq.
Locate Library HoTTM.Infra.Tactics.
Locate Library HoTTM.Foundation.Logic.
Locate Library HoTTM.Foundation.Equivalence.
```

## Equivalent environments

Make, Dune, the plugins and both regression suites can run directly with installed dependencies. Provide the versions above with native OCaml dynamically loadable plugins and Rocq/Elpi development libraries, Findlib, a matching native C and binary toolchain with its platform headers and libraries, a POSIX shell, GNU Make, the build utilities, rsync and Python 3.11 or later with filelock. The vendor checkout uses relative symlinks. The isolated audit compiles an additional native plugin with `ocamlfind ocamlopt`.

In a common-prefix installation the Makefile looks under the directory printed by `rocq c -where` for `user-contrib/elpi/elpi.vo`. In a split installation set `TROCQ_BUILD_ROCQPATH` to the directory containing `elpi/elpi.vo`. Configure Findlib for the same installation. If needed, set `TROCQ_BUILD_OCAMLPATH` to its external package search path. The Makefile and isolated runner use the Python runtime's path-list separator. A mixed runtime can override `HOTTM_PATH_SEPARATOR`.

Run `make -j8 all integration check-isolated` in that environment. A provisioner with immutable dependency generations may set `HOTTM_TOOLCHAIN_ID` to an identifier covering compiler, libraries, native tools, SDK and build settings. Without a trustworthy identifier, each independent live Make invocation starts fresh because packages can change in place under identical version numbers. On the mini, a source-only copy with the flake files omitted passed the full build and both suites using preinstalled tools from the Nix store. The Nix executable was absent from the search path and the process had no Nix shell metadata. Independent opam provisioning remains unverified. [Rocq installation and project tools](https://rocq-prover.org/doc/V9.1.0/refman/practical-tools/utilities.html)

## Platform coverage and limits

The flake follows the locked Nixpkgs platform list and checks native OCaml support and package availability. The M1 Mac mini running macOS 15.7.2 and the M4 MacBook Air running macOS 15.7.9 each passed a full build, integration and isolated regressions from a source-only checkout. The mini ran with its Command Line Tools unavailable, an exclusively Nix-store tool search path and only the Nix SDK exposed through the selected developer directory. Apple's compiler, archiver, linker and xcrun shims all failed before the Nix-native compilation and test suites ran. An Xcode bundle was present on disk.

The default shell derivations also evaluated for x86_64, AArch64, i686, ARMv6l, ARMv7l, powerpc64le and riscv64 Linux. These targets need execution on their own builders for a compatibility claim. The pin dropped Intel Darwin and excludes FreeBSD from the selected Findlib package's supported platforms. Native Windows remains unverified. [Pinned Nixpkgs platform list](https://github.com/NixOS/nixpkgs/blob/6dadaf4375be35033e1c84395adbd53ff5fded96/lib/systems/flake-systems.nix)

The pinned Dune/Rocq dependency reader splits an installed external theory path at a space. Use a local cache path without spaces. With the cache outside the checkout, a source directory named `source with spaces` passed the full build and both suites on the mini.

### Repeating the macOS toolchain check

Start in a source-only copy of the checkout, enter `nix develop --ignore-environment --keep HOME --keep TMPDIR --command bash`, and run the following block. It keeps only store directories on the executable path and gives Apple's developer shims a directory containing only the flake's SDK platforms. The temporary selection applies to this shell.

```bash
(
  set -eu
  IFS=: read -ra entries <<< "$PATH"
  store_path=
  for entry in "${entries[@]}"; do
    case "$entry" in /nix/store/*) store_path="${store_path:+$store_path:}$entry" ;; esac
  done
  export PATH="$store_path"
  probe=$(mktemp -d)
  trap 'rm -f "$probe/Platforms"; rmdir "$probe"' EXIT
  ln -s "$DEVELOPER_DIR/Platforms" "$probe/Platforms"
  export DEVELOPER_DIR="$probe"
  for tool in xcrun clang ar ld; do
    if "/usr/bin/$tool" --version >/dev/null 2>&1; then
      echo "Apple's $tool shim unexpectedly succeeded" >&2
      exit 1
    fi
  done
  make -j8 all integration check-isolated
)
```
