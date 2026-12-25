(* Extend only the field prefix inside Prod Inductive. Reuse Rocq's
   inductive, term and where grammars, including their source locations.
   The intermediate field attribute travels with the AST through STM. *)
open Names
open Vernacexpr
open Attributes

let parsing_prod = ref false
(* A field priority starts with a bar and a number. At a branch boundary
   hide only the outer bar from the record-field parser. Nested matches,
   binders and literals still receive their original token stream. *)
let branch_field kw tokens =
  let open Gramlib.LStream in
  let start = count tokens and i = ref 0 and depth = ref 0 in
  let view = from ~loc:(current_loc tokens) (fun _ ->
    let pos = !i in
    let t = peek_nth kw pos tokens in
    incr i;
    let token = match t with
      | Tok.KEYWORD ("(" | "{" | "@{" | "{|" | "[" | "#[" | "match") -> incr depth; t
      | Tok.KEYWORD (")" | "}" | "|}" | "]" | "end") -> decr depth; t
      | Tok.KEYWORD "|" when !depth = 0 ->
        (match peek_nth kw !i tokens with Tok.IDENT _ | Tok.KEYWORD "#[" -> Tok.KEYWORD "." | _ -> t)
      | _ -> t in
    Some (token,get_loc (start+pos) tokens)) in
  let field = Flags.with_option parsing_prod
    (Procq.Entry.parse_token_stream G_vernac.record_field) view in
  njunk kw (count view) tokens; field

let alternatives kw tokens =
  let open Gramlib.LStream in
  let open Constrexpr in
  let peek i = peek_nth kw i tokens in
  let take s = if peek 0 = Tok.KEYWORD s then (junk kw tokens; true) else false in
  let parse e = Procq.Entry.parse_token_stream e tokens in
  let rec joint acc =
    let f = branch_field kw tokens in
    if take ";" then match peek 0 with
      | Tok.KEYWORD (":" | ":>") -> List.rev (f::acc)
      | Tok.KEYWORD ("|" | "." | ";") -> CErrors.user_err ~loc:(current_loc tokens)
        (Pp.str "Expected another joint field or : and the constructor result after ;.")
      | _ -> joint (f::acc)
    else List.rev (f::acc) in
  let rec constructors cs groups =
    if not (take "|") then List.rev cs,List.rev groups else
    let attrs = parse G_vernac.quoted_attributes in
    let c = parse Procq.Prim.identref in
    let bs,groups = match peek 0 with
      | Tok.IDENT _ | Tok.KEYWORD "#[" -> [],(c.CAst.v,joint [])::groups
      | _ -> parse Procq.Constr.binders,groups in
    let (coe,inst),result = match peek 0 with
      | Tok.KEYWORD (":" | ":>" | "::" | "::>") ->
        let flags = parse G_vernac.of_type_inst in
        flags,parse Procq.Constr.lconstr
      | _ -> (NoCoercion,NoInstance),CAst.make (CHole None) in
    let ty = Constrexpr_ops.mkProdCN bs result in
    constructors (((attrs,coe,inst),(c,ty))::cs) groups in
  constructors [] []

(* Use the native header grammar, including cumulative universes. Its
   optional body is absent in the view ending at the outer assignment.
   Peek without consuming the original stream, preserving token locations.
   A leading bar selects alternatives with native constructor binders. *)
let native_definition =
  let parser_fun kw tokens =
    let open Gramlib.LStream in
    let native = Procq.Entry.parse_token_stream Pvernac.Vernac_.inductive_or_record_definition in
    let peek i = peek_nth kw i tokens in
    let error message = CErrors.user_err ~loc:(get_loc (count tokens) tokens) (Pp.str message) in
    let i = ref 0 and depth = ref 0 and lets = ref 0 in
    let header = from ~loc:(current_loc tokens) (fun _ ->
      let t = peek !i and pos = count tokens + !i in
      incr i;
      let t = match t with
        | Tok.KEYWORD ("(" | "{" | "@{" | "{|" | "[" | "#[") -> incr depth; t
        | Tok.KEYWORD (")" | "}" | "|}" | "]") -> decr depth; t
        | Tok.KEYWORD "let" when !depth=0 -> incr lets; t
        | Tok.KEYWORD "in" when !depth=0 && !lets>0 -> decr lets; t
        | Tok.KEYWORD ":=" when !depth=0 && !lets=0 -> Tok.KEYWORD "."
        | _ -> t in
      Some (t,get_loc pos tokens)) in
    let ((name,params,sort,_),_) = native header in
    let n = count header in
    if peek n <> Tok.KEYWORD ":=" then
      CErrors.user_err ~loc:(get_loc (count tokens+n) tokens) (Pp.str "Expected := before product fields.");
    njunk kw (n+1) tokens;
    if peek 0 = Tok.KEYWORD "|" then begin
      let cs,groups = alternatives kw tokens in
      let notes = Procq.Entry.parse_token_stream G_vernac.decl_notations tokens in
      ((name,params,sort,Constructors cs),notes),groups
    end else begin
      let take kwd = if peek 0 = Tok.KEYWORD kwd then (junk kw tokens; true) else false in
      let ident () = Procq.Entry.parse_token_stream Procq.Prim.identref tokens in
      let ctor = match peek 0 with
        | Tok.IDENT _ when (match peek 1 with Tok.IDENT _ | Tok.KEYWORD ("#[" | "_") -> true | _ -> false) ->
          Some (ident ())
        | _ -> None in
      let rec fields acc =
        (match peek 0 with
         | Tok.KEYWORD ("{" | "{|") -> error "Write product fields directly after := or the constructor name."
         | Tok.KEYWORD ("." | ";" | "|") -> error "Expected a product field. Separate fields with ; and end the last one with ."
         | _ -> ());
        (match peek 0 with
         | Tok.IDENT _ when peek 1 = Tok.KEYWORD "{|" ->
           error "Enclose the inherited field inventory in parentheses before :>."
         | _ -> ());
        let f =
          try Flags.with_option parsing_prod
            (Procq.Entry.parse_token_stream G_vernac.record_field) tokens
          with Gramlib.Grammar.Error msg
            when String.starts_with ~prefix:"[natural] expected after '|'" msg ->
            error "Separate product fields with ;. A field priority after | must be a number." in
        if take ";" then fields (f::acc) else List.rev (f::acc) in
      let fs = fields [] in
      if peek 0 = Tok.KEYWORD "|" then error "A product has one constructor. Separate its fields with ;.";
      let receiver = if take "as" then Some (ident ()) else None in
      let notes = Procq.Entry.parse_token_stream G_vernac.decl_notations tokens in
      ((name,params,sort,RecordDecl (ctor,fs,receiver)),notes),[]
    end in
  Procq.Entry.of_parser "Prod Inductive declaration" { parser_fun }

(* Keep the parsed surface for the vernacular printer. Rocq's printer for
   RecordDecl adds grouping braces and loses the inventory spelling. Copy
   only the consumed tokens, preserving adjacency (notably scopes, qualified
   names and unicode suffixes). Peeking beyond the last field is harmless. *)
let definition =
  let parser_fun kw tokens =
    let open Gramlib.LStream in
    let start=count tokens and i=ref 0 in
    let view=from ~loc:(current_loc tokens) (fun _ ->
      let token=peek_nth kw !i tokens in
      let loc=get_loc (start + !i) tokens in
      incr i; Some (token,loc)) in
    let ast=Procq.Entry.parse_token_stream native_definition view in
    let text=Buffer.create 128 and stop=ref max_int in
    for j=0 to count view - 1 do
      let token=peek_nth kw j tokens in
      let loc=get_loc (start+j) tokens in
      if loc.Loc.bp > !stop then Buffer.add_char text ' ';
      Buffer.add_string text (Tok.extract_string true token);
      stop:=loc.Loc.ep
    done;
    njunk kw (count view) tokens;
    ast,Buffer.contents text in
  Procq.Entry.of_parser "printable Prod Inductive declaration" { parser_fun }

let prefix =
  let parser_fun kw tokens =
    let open Gramlib.LStream in
    let peek i = peek_nth kw i tokens in
    if not !parsing_prod then raise Gramlib.Stream.Failure;
    (match peek 0 with
     | Tok.IDENT _ when peek 1 = Tok.KEYWORD "(" ->
       (* A semicolon disambiguates an inventory from a field binder.
          Stop at the first close or colon of a typed binder. *)
       let rec inventory i = match peek i with
         | Tok.KEYWORD ";" -> ()
         | Tok.KEYWORD ")" when i=2 -> ()
         | Tok.IDENT _ | Tok.KEYWORD (":=" | "::=" | "::" | "=") -> inventory (i+1)
         | Tok.KEYWORD ":" when peek (i+1)=Tok.KEYWORD ":=" -> inventory (i+2)
         | _ -> raise Gramlib.Stream.Failure in
       inventory 2
     | _ -> raise Gramlib.Stream.Failure);
    let ident () = Procq.Entry.parse_token_stream Procq.Prim.identref tokens in
    let owner = ident () in
    junk kw tokens;
    let error () = CErrors.user_err ~loc:(current_loc tokens)
      Pp.(str "Expected an inherited field, new := old or new ::= old, separated by ';'.") in
    let rec fields acc =
      match peek 0 with
      | Tok.KEYWORD ")" -> junk kw tokens; List.rev acc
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
         | Tok.KEYWORD ")" -> ()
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
