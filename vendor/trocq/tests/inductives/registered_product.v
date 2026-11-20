(* The registry regression runs this input in fresh Rocq processes, registering
   prod, pair, or both before issuing the actual lookup or derive.param2. *)
From elpi Require Export elpi.
From elpi.apps.derive Require Export param2.

Set Universe Polymorphism.
Inductive prod_R@{i} (A A' : Type@{i}) (RA : A -> A' -> Type@{i})
                     (B B' : Type@{i}) (RB : B -> B' -> Type@{i})
    : A * B -> A' * B' -> Type@{i} :=
| pair_R a a' (ra : RA a a') b b' (rb : RB b b') :
    prod_R A A' RA B B' RB (a, b) (a', b').

Elpi Command check_binary_registration.
Elpi Accumulate Db derive.param2.db.
Elpi Accumulate lp:{{
  main [str Name, str Translation] :- std.do! [
    coq.locate Name Source, coq.locate Translation Target, coq.env.global Source X,
    param X X R, coq.typecheck R _ ok, R = pglobal Target _,
    paramR X X S, coq.typecheck S _ ok, S = pglobal Target _
  ].
}}.
