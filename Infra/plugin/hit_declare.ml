(* Elaborate the abstract algebra before installing the graph presentation.
   Preview and declaration use the same checked vernacular commands. *)
open Hit_syntax

let execute ~loc state source =
  try
    let entry = Procq.eoi_entry Pvernac.Vernac_.vernac_control in
    let raw = Procq.parse_string entry (source ^ ".") in
    let command = Synterp.synterp_control ~intern:Vernacinterp.fs_intern raw in
    let v = command.CAst.v in
    fst (Vernactypes.run (Vernacentries.translate_vernac ~loc ~atts:v.attrs v.expr) state)
  with e when CErrors.noncritical e ->
    CErrors.user_err ~loc Pp.(str source ++ fnl () ++ CErrors.print e)

let run ~preview ~qualified ~levels ~universe ~after input =
  let ((name,_,_) as signature) = input.CAst.v in
  let open Vernactypes in
  typed_vernac { ignore_state with proof = Proof.Reject; prog = Prog.Read } (fun st ->
    let loc = Option.default (Loc.initial Loc.ToplevelInput) input.CAst.loc in
    if Lib.sections_are_opened () then
      CErrors.user_err ~loc (Pp.str "Bind HIT parameters on the declaration, outside a section.");
    let build () =
      let carrier_level=Option.default "hit__h" universe in
      let levels=if Option.has_some universe then levels else levels @ [carrier_level] in
      let algebra, commands, public, inspect = Hit_graph.translate ~qualified ~carrier_level signature in
      let check () =
        let env = Global.env () in
        let typ = Procq.parse_string (Procq.eoi_entry Procq.Constr.lconstr) algebra in
        ignore (Constrintern.interp_type env (Evd.from_env env) typ) in
      let owner, exports = if qualified then name, [name] else name ^ "_HIT", public in
      List.iter (fun n -> Declare.check_exists (Names.Id.of_string n)) exports;
      let export = "Export " ^ owner ^ " (" ^ String.concat ", " exports ^ ")" in
      (* The Prop-valued induction rules and their beta rules call Type-valued
         machinery. Specialize the auxiliary levels for this generated module.
         The public Type-valued motives retain their declared universe. *)
      let setup = ["Module " ^ owner; "Local Set Universe Polymorphism";
        "Local Set Universe Minimization ToSet"; "Local Unset Elimination Schemes";
        "Local Unset Case Analysis Schemes"; "Local Unset Implicit Arguments";
        "Section hit__universes"] @
        (match levels with [] -> [] | _ -> ["Universe " ^ String.concat " " levels]) in
      let commands=commands @
        ["End hit__universes"; "End " ^ owner; export] in
      let state = { prog = NeList.singleton st.prog; proof = None; opaque_access = () } in
      let state = List.fold_left (execute ~loc) state setup in
      check ();
      let state = List.fold_left (execute ~loc) state commands in
      after ();
      if preview then begin
        Feedback.msg_notice (Pp.str ("Normalized signature\n" ^ describe signature ^ "." ^
          "\nRealization: HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid.FreeEqualityGroupoid\nNew axioms: none\n" ^
          String.concat ".\n" (setup @ commands) ^ "."));
        let state = execute ~loc state "Set Printing Universes" in
        ignore (List.fold_left (fun state n ->
          execute ~loc state ("About " ^ owner ^ "." ^ n)) state inspect)
      end
    in
    if preview then Vernacstate.System.protect build ()
    else build ();
    no_state)
