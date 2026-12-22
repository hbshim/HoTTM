(* Extend only the field prefix inside Prod Inductive. Reuse Rocq's
   inductive, term and where grammars, including their source locations.
   The intermediate field attribute travels with the AST through STM. *)
open Names
open Vernacexpr
open Attributes

let parsing_prod = ref false
let definition =
  let parse = Procq.Entry.parse_token_stream Pvernac.Vernac_.inductive_or_record_definition in
  Procq.Entry.of_parser "Prod Inductive declaration"
    { parser_fun = fun _ -> Flags.with_option parsing_prod parse }

let prefix =
  let parser_fun kw tokens =
    let open Gramlib.LStream in
    let peek i = peek_nth kw i tokens in
    if not !parsing_prod then raise Gramlib.Stream.Failure;
    (match peek 0 with
     | Tok.IDENT _ when peek 1 = Tok.KEYWORD "{|" -> ()
     | _ -> raise Gramlib.Stream.Failure);
    let ident () = Procq.Entry.parse_token_stream Procq.Prim.identref tokens in
    let owner = ident () in
    junk kw tokens;
    let error () = CErrors.user_err ~loc:(current_loc tokens)
      Pp.(str "Expected an inherited field, new := old or new ::= old, separated by ';'.") in
    let rec fields acc =
      match peek 0 with
      | Tok.KEYWORD "|" -> Procq.Entry.parse_token_stream Procq.Prim.bar_cbrace tokens; List.rev acc
      | Tok.IDENT _ ->
        let name = ident () in
        let rename kind n =
          njunk kw n tokens;
          (match peek 0 with Tok.IDENT _ -> () | _ -> error ());
          let source = ident () in
          let q = Libnames.qualid_of_ident ?loc:source.loc source.v in
          VernacFlagList [CAst.make (kind,VernacFlagLeaf (FlagQualid q))] in
        (* Never reserve ::= in the term language. Its tokenization
           depends on which notations have already been loaded. *)
        let value = match peek 0 with
          | Tok.KEYWORD ":=" -> rename "local" 1
          | Tok.KEYWORD "::=" -> rename "public" 1
          | Tok.KEYWORD ":" when peek 1 = Tok.KEYWORD ":=" -> rename "public" 2
          | Tok.KEYWORD "::" when peek 1 = Tok.KEYWORD "=" -> rename "public" 2
          | _ -> VernacFlagEmpty in
        let item = CAst.make ?loc:name.loc (Id.to_string name.v,value) in
        (match peek 0 with
         | Tok.KEYWORD ";" -> junk kw tokens
         | Tok.KEYWORD "|" -> ()
         | _ -> error ());
        fields (item :: acc)
      | _ -> error () in
    owner, CAst.make ?loc:owner.loc ("fields",VernacFlagList (fields []))
  in
  Procq.Entry.of_parser "inherited field list" { parser_fun }

let () =
  let open Procq in
  let rule = Rule.(next (next (next (next stop (Symbol.nterm prefix))
    (Symbol.token (Tok.PKEYWORD ":>"))) (Symbol.nterm Constr.lconstr))
    (Symbol.nterm G_vernac.decl_notations)) in
  let field rfu_notation ty _ (owner,attr) _ =
    AssumExpr (CAst.map (fun id -> Name id) owner,[],ty),
    { rfu_coercion=AddCoercion; rfu_instance=NoInstance; rfu_priority=None;
      rfu_attrs=[attr]; rfu_notation } in
  grammar_extend G_vernac.record_field (Reuse (None,[Production.make rule field]))

(* The list is an inventory, never an instruction to permute a telescope. *)
let resolve ids = function
  | [] -> List.map (fun id -> id,None,None) ids
  | [{CAst.v=(_,VernacFlagList entries);loc}] ->
    let add map {CAst.v=(name,value);loc} =
      let id = Id.of_string name in
      let source,names = match value with
        | VernacFlagEmpty -> id,(id,None,loc)
        | VernacFlagList [{CAst.v=(kind,VernacFlagLeaf (FlagQualid q));_}]
          when Libnames.qualid_is_ident q && (kind = "local" || kind = "public") ->
          let source = Libnames.qualid_basename q in
          source,(if kind = "local" then source,Some id,q.CAst.loc else id,None,loc)
        | _ -> CErrors.user_err ?loc (Pp.str "Invalid inherited field specification.") in
      if not (List.exists (Id.equal source) ids) then
        CErrors.user_err ?loc Pp.(str "Unknown inherited field " ++ Id.print source ++ str ".");
      if Id.Map.mem source map then
        CErrors.user_err ?loc Pp.(str "Repeated inherited field " ++ Id.print source ++ str ".");
      Id.Map.add source names map in
    let map = List.fold_left add Id.Map.empty entries in
    let missing = List.filter (fun id -> not (Id.Map.mem id map)) ids in
    if missing <> [] then CErrors.user_err ?loc
      Pp.(str "Missing inherited fields: " ++ prlist_with_sep pr_comma Id.print missing ++ str ".");
    List.map (fun id -> Id.Map.find id map) ids
  | _ -> CErrors.user_err (Pp.str "Expected one complete inherited field list.")
