From HoTTM.Infra.Tactics Require Export All.
From Trocq Require Import Param.

(* Rocq-Elpi 3.4 exposes its tactic arguments through the Ltac1 grammar.
   Only argument marshalling crosses this boundary. *)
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


Ltac2 under (relation : constr) (family : constr) :=
  ltac1:(r f |- elpi trocq "using" ltac_term:(r) ltac_term:(f))
    (Ltac1.of_constr relation) (Ltac1.of_constr family).

Ltac2 forward (relation : constr) (hypothesis : constr) :=
  ltac1:(r h |- elpi trocq "forward" ltac_term:(r) ltac_term:(h))
    (Ltac1.of_constr relation) (Ltac1.of_constr hypothesis).
