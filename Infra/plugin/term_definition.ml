(* Interpret only the plain, typed Definition AST selected by the public
   HoTTM sentence parser. Keep the AST itself as a typed vernac argument,
   including source locations. Never pretty-print and reparse a term. *)
open Names
open Vernacexpr
open Universe_minimization

let rec explicit () found c =
  let open Constrexpr in
  found || match c.CAst.v with
  | CRef (_,Some _) | CAppExpl ((_,Some _),_) | CProj (_,(_,Some _),_,_)
  | CSort (_,Glob_term.UNamed _) | CArray (Some _,_,_,_)
  | CGenarg _ | CGenargGlob _ | CFix _ | CCoFix _ | CCases _ -> true
  | _ -> Constrexpr_ops.fold_constr_expr_with_binders (fun _ () -> ()) explicit () false c

let maintained_prefix () =
  match String.split_on_char '.' (DirPath.to_string (Lib.library_dp ())) with
  | "HoTTM" :: ("Foundation" | "Infra") :: _ | "Trocq" :: _ -> true
  | _ -> false

let declare ~scope lid binders ty value =
  let env = Global.env () and name = lid.CAst.v in
  Declare.check_exists name;
  if Dumpglob.dump () then Dumpglob.dump_definition lid false "def";
  let initial,decl = Constrintern.interp_univ_decl_opt env None in
  let sigma,(body,typ),impargs =
    ComDefinition.interp_definition ~program_mode:false env initial
      Constrintern.empty_internalization_env binders None value (Some ty) in
  let body = match typ with
    | Some types -> automatic name env sigma decl types body
    | None -> body in
  let cinfo = Declare.CInfo.make ?loc:lid.loc ~name ~typ ~impargs () in
  let info = Declare.Info.make ~scope ~kind:Decls.(IsDefinition Definition)
      ~poly:true ~udecl:decl () in
  ignore (Declare.declare_definition ~info ~cinfo ~opaque:false ~body sigma)

(* Program mode and polymorphism are interpretation state. Test them at
   execution, not when the STM parses ahead. Keep the normal command's
   program-state transition for all unsupported or disabled declarations. *)
let interpret ast ?loc ~atts () =
  let original = Vernacentries.translate_vernac ?loc ~atts (VernacSynPure ast) in
  match ast, original with
  | VernacDefinition ((NoDischarge,Decls.Definition),
      ({CAst.v=Name name; loc},None),DefineBody (bl,None,c,Some ty)),
    Vernactypes.TypedVernac {spec={prog=Modify;proof=Ignore;opaque_access=Ignore};run} ->
    Vernactypes.vtmodifyprogram (fun ~pm ->
      let ordinary why =
        report name (fun () -> "unchanged: " ^ why);
        let result,() = run { Vernactypes.no_state with prog=pm } in result.prog in
      if not (enabled.get ()) then ordinary "disabled"
      else if Lib.sections_are_opened () || maintained_prefix () then ordinary "unsupported scope"
      else
        let flags = Attributes.parse Vernacentries.DefAttributes.def_attributes atts in
        if flags.program || not flags.polymorphic || flags.canonical_instance ||
           Option.has_some flags.typing_flags || Option.has_some flags.using ||
           Option.has_some flags.user_warns then ordinary "unsupported declaration flags"
        else if explicit () false (Constrexpr_ops.mkLambdaCN bl c) || explicit () false ty
        then ordinary "explicit instance or unsupported syntax"
        else (declare ~scope:flags.scope (CAst.make ?loc name) bl ty c; pm))
  | _ -> original

(* No additional surface grammar for this extension. The printer and STM
   classifier both see the original Definition. *)
let argument,_ = Vernacextend.vernac_argument_extend ~plugin:(Some "HoTTM.language")
    ~name:"hottm_typed_definition"
    { arg_parsing = Arg_alias Pvernac.Vernac_.gallina;
      arg_printer = (fun _ _ ast -> Ppvernac.pr_vernac_expr (VernacSynPure ast)) }

let command = Vernacextend.declare_dynamic_vernac_extend
    ~command:{ext_plugin="HoTTM.language";ext_entry="HoTTMTypedDefinition";ext_index=0}
    ~depr:false
    (fun ast ~atts -> Vernac_classifier.classify_vernac
       (CAst.make {control=[];attrs=atts;expr=VernacSynPure ast}))
    (TyNonTerminal (Extend.TUentry (Genarg.get_arg_tag argument),TyNil))
    interpret

let route ast =
  match ast.CAst.v with
  | {attrs=[];expr=VernacSynPure (VernacDefinition ((NoDischarge,Decls.Definition),
        ({CAst.v=Name _;_},None),DefineBody (_,None,_,Some _)) as d); _} ->
    let arg = Genarg.in_gen (Genarg.rawwit argument) d in
    CAst.map (fun x -> {x with expr=VernacSynterp (VernacExtend (command,[arg]))}) ast
  | _ -> ast
