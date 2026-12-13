# Building in HoTTM

From the HoTTM repository root, run

```sh
nix develop
make -j8 trocq
make -j8 check-isolated
```

The first target builds the foundation with Dune, builds the editable Trocq
sources with the local Makefiles, and installs into `.trocq-dev/Trocq` inside the checkout’s machine-local build cache.
The second builds its own core, backend and bridge in a fresh workspace.
It runs the vendored regression suite and the HoTTM native datatype, substitution, function, universe and inductive checks there. The downstream modular and finite tuple examples run with `make -j8 integration`. It can also be run on its own.
Rerun these targets after editing a Rocq or Elpi file. The source build uses
the explicit foundation load path and the pinned Rocq-Elpi installation.

For the full downstream Dune build, run `make -j8 all`. See the
[developer reference](../../docs/trocq-architecture.md) and the
[modification notice](MODIFICATIONS.md).
