# Building in HoTTM

From the HoTTM repository root, run

```sh
nix develop
make -j8 trocq
make -j8 check
```

The first target builds the foundation with Dune, builds the editable Trocq
sources with the local Makefiles, and installs into `.trocq-dev/Trocq`.
The second also runs the upstream tests and both HoTTM regression suites.
Rerun these targets after editing a Rocq or Elpi file. The source build uses
the explicit foundation load path and the pinned Rocq-Elpi installation.

See the parent [README](../../README.md) and the [modification notice](MODIFICATIONS.md).
