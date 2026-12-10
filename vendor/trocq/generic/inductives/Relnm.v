From Trocq.Elpi.inductives Extra Dependency "relnm.elpi" as relnm.
From Trocq.Elpi.inductives Extra Dependency "polymorphic.elpi" as polymorphic.
From Trocq Require Import sym symK RsymK Param_lemmas mapn map4. 
Import HoTTNotations.

From elpi.apps Require Import derive derive.param2.

From Trocq Require Export Stdlib Hierarchy Param_lemmas.
Unset Uniform Inductive Parameters. 

(* Version 3.4's default dispatch uses [global] for inductive translations.
   Its in-progress recursive inductives are not in Rocq's environment yet. *)
#[superglobal] Elpi Accumulate derive.param2.db lp:{{
  pred trocq.completed-inductive i:gref.
  trocq.completed-inductive (indt I) :- param-done (indt I).
  trocq.completed-inductive (indc K) :- param-done (indc K), !.
  trocq.completed-inductive (indc K) :- coq.env.indc->indt K I _, param-done (indt I).

  pred trocq.registered-inductive i:term, o:term, o:term.
  trocq.registered-inductive T T R :-
    coq.env.global G T, trocq.completed-inductive G,
    param.gref G G Ref, coq.env.univpoly? Ref _, coq.env.global Ref R.

  :before "param:gref" param T U R :- trocq.registered-inductive T U R, !.
  :before "paramR:gref" paramR T U R :- trocq.registered-inductive T U R, !.
}}.

Elpi Accumulate derive File relnm.
Elpi Accumulate derive File polymorphic.
Elpi Accumulate derive lp:{{

dep1 "relnm" "rsymK".
dep1 "relnm" "mapn".
derivation (indt T) Prefix ff (derive "relnm" (derive.relnm.main T Prefix) (trocq.db.param-ind-done T)).

% An explicit selection makes failure of any prerequisite a command error.
derivation (indt I) Prefix ff (derive "trocq_poly" (trocq.poly I Prefix) (trocq.poly-done I)) :-
  get-option "only" Selected, std.mem! Selected (get-option "trocq_poly" _).
}}.
