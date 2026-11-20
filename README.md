# HoTTM

## Building HoTTM with Trocq

The editable Trocq subtree is in `vendor/trocq/`. From this repository root run

```sh
nix develop
make -j8
make -j8 check
```

The default target first builds the five modules in `Foundation/Core/` as the
standalone Dune theory `HoTTM.Foundation`. Their logical import names are
unchanged. The vendor Makefile then compiles Trocq against those objects and
installs it into `.trocq-dev/Trocq`. Finally Dune builds the bridge and the
De Morgan development. Dune excludes `vendor/` from the qualified HoTTM
theory. The shell supplies the pinned Rocq 9.1 and Rocq-Elpi 3.4.0 toolchain.

Use `make -j8 trocq` for the backend alone. `make -j8 check` also runs
the upstream `test-std` suite, the native path and strong transfer regressions,
54 strong arrow and dependent-product cases, and 36 universe cases. The
complete proof terms and assumption reports are in
`_build-local/trocq-funext.log` and `_build-local/trocq-univalence.log`.
`make -j8 all` additionally attempts the full Dune workspace, including drafts.

## Relation paths

Import `HoTTM.Infra.Trocq.Bridge` to activate the polymorphic proofs.

```coq
Trocq Register Funext funext happly_funext.
Trocq Register RelationPaths relation_path path_relation_section.
```

`relation_path_equiv A B` has type `Param44.Rel A B ≃ (A = B)` with HoTTM
equality. Its forward map applies `ua` to the equivalence extracted from the
two directions of a relation. Its inverse transports the identity relation
along a native path. The identity relation, both graph maps, and both Map4
sections use the inductive `HoTTM.Foundation.Equality.eq`. Importing
`Trocq` gives `=` this same meaning. Weak universe rules work before
either registration.

The native-equality audit checks the transitive kernel dependencies of the
backend's mathematical modules, including the generated rules and the stock
datatype relations. The two matrices also check the globals used by the completed proofs,
their printed universe constraints and their assumptions. `rocq check`
independently rechecks the compiled matrices. One strong transfer runs
strictly above the universe of Corelib's monomorphic `eq_sym`.

The backend source guide describes the section proof and Elpi rule generation.
[Source guide](vendor/trocq/docs/codebase.md) · [Upstream provenance and license](vendor/trocq/MODIFICATIONS.md)

(* `-indices-matter` is a conservative HoTT universe-discipline choice,
   not a known logical consequence of univalence.

   Without it, indexed inductives (notably identity types) may live in
   universes below those of their index types, effectively giving extra
   judgmental resizing / local-smallness behavior.

   Historically, this was introduced because such behavior did not look
   obviously compatible with the intended univalent semantics.  The Coq
   8.5 release notes describe `-indices-matter` as being added "to ensure
   compatibility with the univalence axiom" [1].

   Michael Shulman later described the original concern more cautiously:
   he did not remember an explicit contradiction having been derived;
   rather, having identity types of types in all universes collapse into
   the bottom universe "seemed unlikely to be consistent" [2].

   So the flag is best read as:

     "use the standard predicative HoTT universe discipline"

   rather than:

     "otherwise univalence is known to be inconsistent".

   The current Coq/Rocq HoTT library still requires `-indices-matter` [3].

   If the more permissive rule is consistent, there is no purely logical
   reason to reject it.

   References (links at the bottom):
     [1] Coq 8.5 Reference Manual / release notes on `-indices-matter`
     [2] Michael Shulman, HoTT mailing-list discussion, Dec. 2017
     [3] Current HoTT/Coq-HoTT package configuration
 *)

(* References:

   [1] Coq 8.5 Reference Manual / release notes on `-indices-matter`

   https://coq-distrib.s3-website.fr-par.scw.cloud/V8.5pl3/files/Reference-Manual.pdf

   [2] Michael Shulman, HoTT mailing-list discussion, Dec. 2017

   https://groups.google.com/g/homotopytypetheory/c/RxXqHX8W6Dw

   [3] Current HoTT/Coq-HoTT package configuration

   https://github.com/HoTT/Coq-HoTT/blob/master/coq-hott.opam

 *)
