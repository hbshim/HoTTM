# HoTTM adaptation

The HoTTM source distribution as adapted through 2026-12-13 includes the changes listed below. The upstream LGPL license accompanies this adaptation, together with the GPL version 3 text it incorporates. [LGPL](LICENSE) · [GPL](../../docs/licenses/GNU-GPL-3.0.txt)

HoTTM vendors Trocq by Cyril Cohen, Enzo Crance and Assia Mahboubi, copyright
Inria & MERCE and the holders named in the individual files. The upstream
revision is `6535cc65386464058f1848a8302971f93dfeb5c8`. The original license,
attribution and file headers accompany the source. [Upstream revision](https://github.com/rocq-community/trocq/commit/6535cc65386464058f1848a8302971f93dfeb5c8) · [LICENSE](LICENSE) · [AUTHORS](AUTHORS)

The adaptation of 29 December 2026 re-exports `Relnm` from `generic/Trocq.v`. This keeps the public derivation interface available when the HoTTM bridge selects a backend through its main import.

The parent Git history contains the upstream subtree import at `d73777e`
and the subsequent import of the complete edited function-extensionality
checkout at `fe13a98`. The working two-equality integration is preserved at
`hottm-before-native-equality` (`8477ec3`). To inspect the original HoTT proofs, run
`git show 6535cc65386464058f1848a8302971f93dfeb5c8:hott/Param_Type.v` from HoTTM.

| Modified upstream files in this directory | HoTTM changes |
| --- | --- |
| `std/_CoqProject`, `examples/std/_CoqProject`, `tests/_CoqProject.std` | The build load path includes the native numeral libraries in the cumulative prefix through equivalences. |
| `std/Stdlib.v`, `std/Param_arrow.v`, `std/Param_forall.v` | Concrete extensionality, native evaluation, and native Map4 coherence |
| `std/HoTTNotations.v`, `std/Hierarchy.v`, `std/Common.v`, `std/Param_lemmas.v`, `generic/Trocq.v` | Native paths, sigma types, graph induction and equivalence witnesses |
| `generic/Param_paths.v`, `Param_sigma.v`, `Param_trans.v`, `Param_vector.v`, `Param_bool.v` | Native evidence for path squares, dependent pairs, composition and native datatypes |
| `generic/inductives/{mR,injK}.v`, `elpi/inductives/{injK,Rm,mRRmK,RsymK,utils}.elpi` | Native elimination, transport and split inverses in derived proofs |
| `generic/Param_{prod,list,option,sum,nat,bool,Empty}.v`, `generic/inductives/{mapn,Relnm}.v` | Polymorphic binary relations and constructor registration. Map and full-relation generation run through the shared `derive` hooks, including the strict `trocq_poly` entry point. |
| `elpi/inductives/{mymap,injection_lemmas,mR,injK,Rm,sym,symK,mRRmK,relnm,utils}.elpi` | Independent universe instances in map and relation databases, native constructor injection and recursive coherence |
| `elpi/generation/{hierarchy,param-prop}.elpi`, `elpi/param-class-util.elpi` | Native identity and transport, instance-preserving weakening |
| `examples/list_option.v`, `examples/nat_ind.v` | Split-map examples using HoTTM inverses |
| `std/Param_Type.v`, `elpi/generation/param-type.elpi`, `elpi/generation/pparam-type.elpi` | Generate the strong universe rules over full relations and retain the weak sort dispatcher |
| `elpi/generation/param-arrow.elpi`, `elpi/generation/param-forall.elpi` | Generate concrete strong product rules |
| `elpi/vernac.elpi`, `elpi/database.elpi`, `elpi/data.elpi`, `elpi/param.elpi` | Check witness signatures, store references, instantiate them and verify sort conversion |
| `elpi/tactic.elpi`, `elpi/data.elpi` | Scope a relation to one tactic call, translate goals with `comap` and hypotheses with `map`, and select weakenings that reach the required class |
| `Makefile`, `Makefile.local.common`, `std/_CoqProject`, `tests/_CoqProject.std`, `examples/std/_CoqProject` | Local installation, foundation load path and Elpi rebuild dependencies |
| `README.md`, `INSTALL.md`, `docs/codebase.md` | Editable build and backend documentation |

The new HoTTM-specific components in this subtree are
`elpi/generation/funext.elpi`, `elpi/inductives/polymorphic.elpi`,
`tests/inductives/{registered_product,derive_registered_product,polymorphic}.v`, `std/TypeWitness.v`,
`std/RelPaths.v`, and this notice. HoTTM owns the foundations in
`Foundation/`, the registrations in `Infra/TrocqBridge.v`, and the
integration regressions in `Tests/Trocq/` at the parent repository root.
The parent build supplies the toolchain and installation prefix. Standalone
opam package manifests were removed. The earlier adaptation removed the external
Coq-HoTT backend, its examples and its distribution infrastructure. The
full list of changes since upstream is available with
`git diff --name-status d73777e -- vendor/trocq` from the parent root.


The native backend uses HoTTM’s witness-carrying relational composition, equality action and contractible fibres. The public rules and constructor classifiers use HoTTM’s datatypes. The isolated interoperability fixture derives separate rules on explicitly selected Corelib input types. The mathematical proofs and maintained examples use Ltac2. In `elpi/tactic.elpi` the forward translation returns its typed value to the caller. `generic/TrocqLtac2.v` supplies the Rocq-Elpi argument adapters. The four Mathematical Components examples in `examples/std` are preserved as upstream references. Their native mathematical applications live in HoTTM’s own arithmetic experiment and integration suite. [Native applications](../../Tests/Integration/ModularTransfer.v)
