# Trocq for HoTTM

This subtree contains HoTTM’s adaptation of the Trocq translation and its relational hierarchy. It uses HoTTM equality, fibres and equivalences, with native datatype registrations. The isolated test suite also derives rules on Rocq datatypes supplied as inputs. [Local build](INSTALL.md) · [Modification notice](MODIFICATIONS.md)

<!---
This file was generated from `meta.yml`, please do not edit manually.
Follow the instructions on https://github.com/coq-community/templates to regenerate.
--->
# Trocq

[![Contributing][contributing-shield]][contributing-link]
[![Code of Conduct][conduct-shield]][conduct-link]
[![Zulip][zulip-shield]][zulip-link]
[![DOI][doi-shield]][doi-link]


[contributing-shield]: https://img.shields.io/badge/contributions-welcome-%23f7931e.svg
[contributing-link]: https://github.com/coq-community/manifesto/blob/master/CONTRIBUTING.md

[conduct-shield]: https://img.shields.io/badge/%E2%9D%A4-code%20of%20conduct-%23f15a24.svg
[conduct-link]: https://github.com/coq-community/manifesto/blob/master/CODE_OF_CONDUCT.md

[zulip-shield]: https://img.shields.io/badge/chat-on%20zulip-%23c1272d.svg
[zulip-link]: https://coq.zulipchat.com/#narrow/stream/237663-coq-community-devs.20.26.20users


[doi-shield]: https://zenodo.org/badge/DOI/10.5281/zenodo.10492403.svg
[doi-link]: https://doi.org/10.5281/zenodo.10492403

Trocq is a modular parametricity plugin for Coq. It can be used to
achieve proof transfer by both translating a user goal into another,
related, variant, and computing a proof that proves the corresponding implication.

The plugin features a hierarchy of structures on relations, whose
instances are computed from registered user-defined proof via
parametricity. This hierarchy ranges from structure-less relations
to an original formulation of type equivalence. The resulting
framework generalizes [raw
parametricity](https://arxiv.org/abs/1209.6336), [univalent
parametricity](https://doi.org/10.1145/3429979) and
[CoqEAL](https://github.com/coq-community/coqeal), and includes them
in a unified framework.

The plugin computes a parametricity translation "à la carte", by
performing a fine-grained analysis of the requires properties for a
given proof of relatedness. In particular, it is able to prove
implications without resorting to full-blown type equivalence,
allowing this way to perform proof transfer without necessarily
pulling in the univalence axiom.

The plugin is implemented in Coq-Elpi and the code of the
parametricity translation is fairly close to a pen-and-paper
sequent-style presentation.

## Upstream project and attribution

- Author(s):
  - Samy Avrillon
  - Cyril Cohen (initial)
  - Enzo Crance (initial)
  - Lucie Lahaye
  - Assia Mahboubi (initial)
- Rocq-community maintainer(s):
  - Samy Avrillon ([**@MysaaJava**](https://github.com/MysaaJava))
  - Cyril Cohen ([**@CohenCyril**](https://github.com/CohenCyril))
  - Enzo Crance ([**@ecranceMERCE**](https://github.com/ecranceMERCE))
  - Lucie Lahaye ([**@lweqx**](https://github.com/lweqx))
  - Assia Mahboubi ([**@amahboubi**](https://github.com/amahboubi))
  - Tomas Vallejos ([**@Tvallejos**](https://github.com/Tvallejos))
- License: [GNU Lesser General Public License v3.0](LICENSE)
- Compatible Rocq/Coq versions: 9.0 and 9.1
- Additional dependencies:
  - [Coq-Elpi](https://github.com/LPCIC/coq-elpi)
- Rocq/Coq namespace: `Trocq`
- Related publication(s):
  - [Trocq: Proof Transfer for Free, With or Without Univalence](https://hal.science/hal-04177913/document) 
  - [Artifact Report: Trocq: Proof Transfer for Free, With or Without Univalence](https://hal.science/hal-04623207/document) 
  - [Trocq: Proof Transfer for Free, Beyond Equivalence and Univalence](https://hal.science/hal-05192017/document) 

## Building and using the HoTTM adaptation

Build the editable sources from the HoTTM root with the pinned toolchain.
The developer reference describes the native relation hierarchy and the
tutorial demonstrates the registered commands in kernel-checked proofs.
[Build instructions](INSTALL.md) · [Developer reference](../../docs/trocq-architecture.md) · [Proof tutorial](../../docs/trocq-tutorial.md)

The [upstream tutorial](https://rocq-community.org/trocq/index.html#/quick-start)
and the paper examples in this subtree document the original distribution.
