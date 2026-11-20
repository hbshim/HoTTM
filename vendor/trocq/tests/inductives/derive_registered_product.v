(* Stock 3.4.0 fails on prod_R at the derive.param2 command. Stock 3.5.1 and
   the Trocq-local registry can both derive this nested relation. *)
From elpi.apps.derive Require Import param2.
Require Import registered_product.

Elpi derive.param2.register "prod" "prod_R".
Inductive Wrapped (A B : Type) := wrap (p : A * B).
Elpi derive.param2 "Wrapped".
Check Wrapped_R.
