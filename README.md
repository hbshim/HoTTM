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
