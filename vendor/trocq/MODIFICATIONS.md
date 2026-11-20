# HoTTM adaptation

HoTTM vendors Trocq by Cyril Cohen, Enzo Crance and Assia Mahboubi, copyright
Inria & MERCE and the holders named in the individual files. The upstream
revision is `6535cc65386464058f1848a8302971f93dfeb5c8`. The original license,
attribution and file headers accompany the source. [Upstream revision](https://github.com/rocq-community/trocq/commit/6535cc65386464058f1848a8302971f93dfeb5c8) · [LICENSE](LICENSE) · [AUTHORS](AUTHORS)

The parent Git history contains the upstream subtree import at `d73777e`
and the subsequent import of the complete edited function-extensionality
checkout at `fe13a98`. To inspect the original HoTT proofs, run
`git show 6535cc65386464058f1848a8302971f93dfeb5c8:hott/Param_Type.v` from HoTTM.

| Modified upstream files in this directory | HoTTM changes |
| --- | --- |
| `std/Stdlib.v`, `std/Param_arrow.v`, `std/Param_forall.v` | Concrete function extensionality, its evaluation law and equality registration order |
| `std/Param_Type.v`, `elpi/generation/param-type.elpi`, `elpi/generation/pparam-type.elpi` | Generate the strong universe rules over full relations and retain the weak sort dispatcher |
| `elpi/generation/param-arrow.elpi`, `elpi/generation/param-forall.elpi` | Generate concrete strong product rules |
| `elpi/vernac.elpi`, `elpi/database.elpi`, `elpi/data.elpi`, `elpi/param.elpi` | Check witness signatures, store references, instantiate them and verify sort conversion |
| `Makefile`, `Makefile.local.common`, `.gitignore`, `std/_CoqProject`, `tests/_CoqProject.std`, `examples/std/_CoqProject` | Local installation, foundation load path and Elpi rebuild dependencies |
| `README.md`, `INSTALL.md`, `docs/codebase.md` | Editable build and backend documentation |

The new HoTTM-specific components in this subtree are
`elpi/generation/funext.elpi`, `std/NativeEquality.v`, `std/TypeWitness.v`,
`std/RelPaths.v`, and this notice. HoTTM owns the foundations in
`Foundation/Core/` and the registrations and regression tests in `Infra/Trocq/`
at the parent repository root. The earlier adaptation removed the external
Coq-HoTT backend, its examples and its distribution infrastructure. The
full list of changes since upstream is available with
`git diff --name-status d73777e -- vendor/trocq` from the parent root.
