(* Pass a parsed higher inductive signature to Elpi and execute or preview its Rocq declarations. *)
open Hit_syntax
module E = Elpi.API
module Programs = Elpi_plugin.Rocq_elpi_programs.Interp
module Vernacular = Elpi_plugin.Rocq_elpi_vernacular

(* [quoted] receives names from the grammar and the derived scheme prefix. *)
let quoted s = "\"" ^ s ^ "\""
let list f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let node tag args = "(" ^ String.concat " " (tag :: args) ^ ")"

let rec encode = function
  | Inverse _ | Concat _ -> CErrors.user_err (Pp.str "Specify the equality scope on the path expression, e.g. (p⁻¹ · q)%_eq.")
  | Ref s -> node "h-ref" [quoted s; "[]"]
  | App (Ref s,args) -> node "h-ref" [quoted s; list encode args]
  | App (App (f,xs),ys) -> encode (App (f,xs @ ys))
  | App _ -> CErrors.user_err (Pp.str "Expected a named head in a HIT application.")
  | Pi (ns,a,b) ->
    let binder n body = node "h-pi" [quoted n; encode a; body] in
    List.fold_right binder (if ns = [] then [""] else ns) (encode b)
  | Eq (a,b) -> node "h-eq" [encode a; encode b]

let translate ~loc ~qualified (name,params,ctors) =
  let param (ns,t) = List.map (fun n -> node "h-bind" [quoted n; encode t]) ns in
  let ctor = function
    | Point (n,t) -> node "h-point" [quoted n; encode t]
    | Path (n,t,a) -> node "h-path" [quoted n; encode t; encode a] in
  let prefix = if qualified then "" else name ^ "_" in
  let query = String.concat " " ["hit-generate"; quoted name; quoted prefix;
    list Fun.id (List.concat_map param params); list ctor ctors; "Algebra Commands Public Inspect"] in
  let elpi = Programs.ensure_initialized () in
  let src = Elpi_plugin.Rocq_elpi_utils.of_coq_loc loc in
  let ast = Programs.parse_goal ~elpi ~loc src query in
  let program = match Vernacular.Interp.get_and_compile ~loc ["hottm";"hit"] with
    | Some (p,_) -> p
    | None -> CErrors.user_err ~loc (Pp.str "Import HoTTM.Infra.TrocqHITTranslation to load the signature translation.") in
  match Vernacular.Interp.run ~loc program (Vernacular.Ast (Fun.id,ast)) with
  | E.Execute.Success sol ->
    let string t = match E.RawData.look ~depth:0 t with
      | E.RawData.CData s when E.RawOpaqueData.is_string s -> E.RawOpaqueData.to_string s
      | _ -> CErrors.anomaly (Pp.str "HIT translation returned a malformed plan.") in
    let get var = E.Data.StrMap.find var sol.assignments in
    let strings var = List.map string (E.Utils.lp_list_to_list ~depth:0 (get var)) in
    string (get "Algebra"), strings "Commands", strings "Public", strings "Inspect"
  | E.Execute.Failure -> CErrors.user_err ~loc (Pp.str "Unsupported HIT signature.")
  | E.Execute.NoMoreSteps -> CErrors.user_err ~loc (Pp.str "Elpi exhausted its signature translation step limit.")

let execute ~loc state source =
  try
    let entry = Procq.eoi_entry Pvernac.Vernac_.vernac_control in
    let raw = Procq.parse_string entry (source ^ ".") in
    let command = Synterp.synterp_control ~intern:Vernacinterp.fs_intern raw in
    let v = command.CAst.v in
    fst (Vernactypes.run (Vernacentries.translate_vernac ~loc ~atts:v.attrs v.expr) state)
  with e when CErrors.noncritical e ->
    CErrors.user_err ~loc Pp.(str source ++ fnl () ++ CErrors.print e)

let run ~preview ~qualified ~after input =
  let ((name,_,_) as signature) = input.CAst.v in
  let open Vernactypes in
  typed_vernac { ignore_state with proof = Proof.Reject; prog = Prog.Read } (fun st ->
    let loc = Option.default (Loc.initial Loc.ToplevelInput) input.CAst.loc in
    if Lib.sections_are_opened () then
      CErrors.user_err ~loc (Pp.str "Bind HIT parameters on the declaration, outside a section.");
    let build () =
      let algebra, commands, public, inspect = translate ~loc ~qualified signature in
      let env = Global.env () in
      let typ = Procq.parse_string (Procq.eoi_entry Procq.Constr.lconstr) algebra in
      ignore (Constrintern.interp_type env (Evd.from_env env) typ);
      let owner, exports = if qualified then name, [name] else name ^ "_HIT", public in
      List.iter (fun n -> Declare.check_exists (Names.Id.of_string n)) exports;
      let export = "Export " ^ owner ^ " (" ^ String.concat ", " exports ^ ")" in
      (* The Prop-valued induction rules and their beta rules call Type-valued
         machinery. Specialize the auxiliary levels for this generated module.
         The public Type-valued motives retain their declared universe. *)
      let commands = ["Module " ^ owner; "Local Set Universe Polymorphism";
        "Local Set Universe Minimization ToSet"; "Local Unset Elimination Schemes";
        "Local Unset Case Analysis Schemes"; "Local Unset Implicit Arguments";
        "Section hit__universes"; "Universe hit__h"] @ commands @
        ["End hit__universes"; "End " ^ owner; export] in
      let state = { prog = NeList.singleton st.prog; proof = None; opaque_access = () } in
      let state = List.fold_left (execute ~loc) state commands in
      after ();
      if preview then begin
        Feedback.msg_notice (Pp.str ("Normalized signature\n" ^ describe signature ^ "." ^
          "\nRealization: HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid.FreeEqualityGroupoid\nNew axioms: none\n" ^
          String.concat ".\n" commands ^ "."));
        let state = execute ~loc state "Set Printing Universes" in
        ignore (List.fold_left (fun state n ->
          execute ~loc state ("About " ^ owner ^ "." ^ n)) state inspect)
      end
    in
    if preview then Vernacstate.System.protect build ()
    else build ();
    no_state)
