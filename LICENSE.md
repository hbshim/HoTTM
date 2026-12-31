# Licensing

A general reuse license for the original HoTTM source code and writing is still undecided. For uses of that material that require copyright permission, please contact the relevant copyright holder through the project maintainer. [Project maintainer](https://github.com/hbshim)

GitHub’s terms allow users to view and fork this public repository on GitHub. Permissions under applicable law, existing licenses and earlier grants continue to apply. [GitHub Terms of Service, section D.5](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service#5-license-grant-to-other-users)

## Material with its own license

The following notices cover third-party material and its adaptations. Follow the terms and copyright notices that apply to the material you use, including notices in individual files.

| Material | License and attribution |
| --- | --- |
| Coq-HoTT proofs and other material identified in source headers, including parts of `Foundation/`, `Mathematics/` and the integration tests | BSD 2-Clause, subject to the file-specific exceptions in the upstream notice. Retain the applicable copyright, conditions and disclaimer. [Upstream license](docs/licenses/Coq-HoTT.txt) · [Credits](docs/licenses/Coq-HoTT-credits.txt) · [Source and attribution](docs/native-mathematics.md#source-and-attribution) |
| Rocq-derived notation and numeral code, including the decimal and hexadecimal algorithms adapted via Coq-HoTT | The covered files carry the INRIA, CNRS and contributors notice and the GNU Lesser General Public License version 2.1. [License text](docs/licenses/Rocq-LGPL-2.1.txt) · [Notations](Foundation/Notations.v) · [Numerals and digit operations](Infra/RocqNumberBridge.v) |
| Trocq [native mathematical sources](Infra/Transfer/README.md), [adapted tests](Tests/Trocq/NativeFixtures/README.md) and [examples](Tests/Trocq/Examples/) | The upstream package identifies its license as `LGPL-3.0-or-later`. The accompanying license includes the LGPL version 3 terms, which incorporate GPL version 3. [Upstream package declaration](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/coq-trocq.opam#L11) · [LGPL text](Infra/Transfer/LICENSE) · [GPL text](docs/licenses/GNU-GPL-3.0.txt) · [Authors](Infra/Transfer/AUTHORS) · [HoTTM modifications](Infra/Transfer/README.md#sources-and-modifications) |
| Proof General integration in `Infra/emacs/hottm-pg.el` | The module retains the GNU General Public License version 3 or later notice from the original Emacs customization. [Source and copyright notice](Infra/emacs/hottm-pg.el) · [GPL version 3](docs/licenses/GNU-GPL-3.0.txt) |
