From Trocq.Elpi Extra Dependency "inductives/mapn.elpi" as mapn.
From Trocq Require Import Database map4.
Unset Uniform Inductive Parameters. 

#[superglobal] Elpi Accumulate trocq.db lp:{{ 

  trocq.db.map-ind I M R :-
    coq.env.global (indt GRI) I,
    trocq.db.map-def (indt GRI) M GRR,
    coq.env.global GRR R.

}}.
Elpi Accumulate derive Db trocq.db.
Elpi Accumulate derive File mapn.

Elpi Accumulate derive lp:{{

dep1 "mapn" "mRRmK".
derivation (indt T) Prefix ff (derive "mapn" (derive.mapn.main T Prefix) (trocq.db.map-ind-done T)).

}}.
