# Local build for HoTTM

Enter the pinned toolchain from the sibling `my-hott` repository with
`nix develop`. From that shell and directory, run

```sh
make -j8 -C ../trocq-hottm test-std
make -j8 -C ../trocq-hottm install-std COQLIBINSTALL="$TROCQ_PREFIX"
```

The shell sets `TROCQ_PREFIX` to HoTTM's writable `.trocq-dev` directory.
The top-level Makefile uses `TROCQ_BUILD_ROCQPATH` to keep the installed
copy out of the source build. Rerun the install command after editing
a Rocq or Elpi file.

This adaptation uses the Stdlib sources in `std/`, the shared Rocq sources
in `generic/`, and the Elpi sources in `elpi/`. The previous Coq-HoTT
backend and its packaging are available in the original Git revision
`6535cc65386464058f1848a8302971f93dfeb5c8`. The local Stdlib test suite
remains the upstream `test-std` suite.
