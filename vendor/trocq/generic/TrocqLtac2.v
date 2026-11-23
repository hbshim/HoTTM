From Ltac2 Require Import Ltac2.
From Trocq Require Import Param.

(* An empty "with" list uses the default translations. Pass the list to
   Elpi's Ltac1 argument directly: Ltac1's ident_list notation expects
   individual identifiers at the call site. *)
Ltac2 transfer (target : constr option) (labels : ident list) :=
  let labels := Ltac1.of_list (List.map Ltac1.of_ident labels) in
  match target with
  | None =>
      ltac1:(labels |- elpi trocq "with" ltac_string_list:(labels)) labels
  | Some g =>
      ltac1:(g labels |- elpi trocq "to" ltac_term:(g) "with" ltac_string_list:(labels))
        (Ltac1.of_constr g) labels
  end.

Ltac2 Notation "trocq" target(thunk(opt(seq("to", constr))))
  labels(opt(seq("with", list0(ident)))) :=
  Control.enter (fun () => transfer (target ()) (Option.default [] labels)).
