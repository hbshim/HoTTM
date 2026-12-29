(** Native entry points. For a goal P we construct Q → P. For a
    hypothesis of type P the action has direction P → Q. *)
From HoTTM.Infra.Tactics Require Export All.
From Trocq Require Import Param.
Declare ML Module "HoTTM.ua".
Declare ML Module "HoTTM.transfer".

Ltac2 @ external action : bool -> constr option -> ident list -> constr -> constr option -> constr :=
  "HoTTM.transfer" "action".

Ltac2 transfer (target : constr option) (labels : ident list) :=
  let f := action false None labels (Control.goal ()) target in
  (* Eliminate the redexes introduced by the abstracted target of a
     dependent product. Preserve named operations and user definitions. *)
  refine '($f _); cbv beta.

Ltac2 Notation "trocq" target(thunk(opt(seq("to", constr))))
  labels(opt(seq("with", list0(ident)))) :=
  Control.enter (fun () => transfer (target ()) (Option.default [] labels)).

Ltac2 under (relation : constr) (family : constr) :=
  let goal := Control.goal () in
  lazy_match! Constr.type relation with
  | Param44.Rel ?a _ =>
    Std.unify goal constr:($family $a);
    let f := action false (Some relation) [] goal None in
    refine '($f _)
  end.

Ltac2 forward (relation : constr) (hypothesis : constr) :=
  let f := action true (Some relation) [] (Constr.type hypothesis) None in
  exact ($f $hypothesis).

Ltac2 @ external preview : ident list -> constr option -> unit :=
  "HoTTM.transfer" "preview".

Ltac2 Notation "trocq" "?" target(thunk(opt(seq("to", constr))))
  labels(opt(seq("with", list0(ident)))) :=
  Control.enter (fun () => preview (Option.default [] labels) (target ())).
