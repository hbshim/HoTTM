(* The public entry controls author-written sentences only. Generated
   declarations continue through vernac_control, which stays unchanged. *)
module LS = Gramlib.LStream
let name = "HoTTM.language"

(* A constructor family with an explicit arity is the ordinary fragment.
   Inspect the delimiters before parsing. A semicolon begins a higher group,
   never a second chance to parse a failed ordinary or higher declaration.
   Mutual families share the kernel's simultaneous positivity check. *)
let ordinary_form tokens k =
  let token i = fst tokens.(i) in
  let leading_bar=ref false in
  let rec scan depth arity body i =
    match token i with
    | Tok.EOI | Tok.KEYWORD "." -> arity
    | Tok.KEYWORD ("(" | "{" | "@{" | "{|" | "[" | "#[" | "match") ->
      scan (depth+1) arity body (i+1)
    | Tok.KEYWORD (")" | "}" | "|}" | "]" | "end") ->
      scan (depth-1) arity body (i+1)
    | Tok.KEYWORD ":" when depth=0 && not body -> scan depth true body (i+1)
    | Tok.KEYWORD ":=" when depth=0 ->
      leading_bar:=(match token (i+1) with Tok.KEYWORD "|" -> true | _ -> false);
      scan depth arity true (i+1)
    | Tok.KEYWORD "|" when depth=0 && body && not !leading_bar ->
      CErrors.user_err ~loc:(snd tokens.(i)) (Pp.str "Start a list of constructor alternatives with |.")
    | Tok.KEYWORD ";" when depth=0 -> false
    | Tok.KEYWORD "with" when depth=0 -> scan depth true false (i+1)
    | _ -> scan depth arity body (i+1) in
  match token (k+1) with
  | Tok.KEYWORD "?" -> false
  | _ -> scan 0 false false (k+1)

let head kw stream =
  let token k = LS.peek_nth kw k stream in
  let rec attributes depth k = match token k with
    | Tok.KEYWORD "]" -> if depth=1 then find (k+1) else attributes (depth-1) (k+1)
    | Tok.KEYWORD ("#["|"[") -> attributes (depth+1) (k+1)
    | Tok.EOI -> None
    | _ -> attributes depth (k+1)
  and find k = match token k with
    | Tok.IDENT w | Tok.KEYWORD w -> begin match w with
      | "Structure" -> Some (k,"Prod")
      | "Inductive" -> Some (k,"Inductive")
      | "Profile" -> find (k + (match token (k+1) with Tok.STRING _ -> 2 | _ -> 1))
      | "Instructions"
      | "Fail" | "Time" | "Succeed" | "Local" | "Global" | "Program"
      | "Monomorphic" | "Polymorphic" -> find (k+1)
      | "Timeout" | "Redirect" -> find (k+2)
      | "#[" -> attributes 1 (k+1)
      | _ -> None end
    | _ -> None in
  find 0

(* These four compatibility schemes specialize a private, sort-polymorphic
   eliminator just as the kernel does for an ordinary inductive. No other
   client or command gets an exception for native quality arguments. *)
let legacy_scheme = ref false
let scheme_header kw stream =
  match LS.peek kw stream with
  | Some (Tok.IDENT "Definition" | Tok.KEYWORD "Definition") ->
    begin match LS.peek_nth kw 1 stream with
    | Tok.IDENT ("EqualitySquare_ind" | "EqualitySquare_sind") ->
      Names.ModPath.to_string (Lib.current_mp ()) = "HoTTM.Foundation.EqualitySquare"
    | Tok.IDENT ("EqualityCube_ind" | "EqualityCube_sind") ->
      Names.ModPath.to_string (Lib.current_mp ()) = "HoTTM.Foundation.EqualityCube"
    | _ -> false end
  | _ -> false

let sentence kw stream =
  match LS.peek kw stream with
  | None | Some Tok.EOI -> LS.junk kw stream; None
  | Some _ ->
    let parse=Procq.Entry.parse_token_stream Pvernac.Vernac_.vernac_control in
    let ast,ordinary=match head kw stream with
      | None when scheme_header kw stream ->
        legacy_scheme := true;
        Fun.protect ~finally:(fun () -> legacy_scheme := false) (fun () -> parse stream,false)
      | None -> parse stream,false
      | Some (index,kind) ->
        (* peek_nth copies the whole prefix on each call. Consume just this
           declaration, retaining the original location of every token.
           Never tokenize a following sentence under the current grammar. *)
        let loc=LS.current_loc stream in
        let rec collect acc =
          let tok=Option.get (LS.peek kw stream) in
          LS.junk kw stream;
          let acc=(tok,LS.current_loc stream)::acc in
          match tok with
          | Tok.KEYWORD "." | Tok.EOI -> Array.of_list (List.rev acc)
          | _ -> collect acc in
        let tokens=collect [] in
        let ordinary=kind="Inductive" && ordinary_form tokens index in
        let prefix=if kind="Prod" then "Prod" else "Higher" in
        let pos=ref 0 in
        let copy _ =
          let i= !pos in incr pos;
          let j=if ordinary || i<=index then i else i-1 in
          if j>=Array.length tokens then None else
          let tok,loc=tokens.(j) in
          let tok=if ordinary then tok else if i=index then Tok.IDENT prefix
            else if i=index+1 then Tok.IDENT "Inductive" else tok in
          Some (tok,loc) in
        let input=LS.from ~loc copy in
        let tree=try parse input with Gramlib.Grammar.Error message ->
          (* The outer stream has advanced. Report the actual offending
             token from the declaration, including under command controls. *)
          let loc=match LS.peek kw input with
            | Some _ -> LS.get_loc (LS.count input) input
            | None -> snd tokens.(Array.length tokens-1) in
          CErrors.user_err ~loc Pp.(str "Syntax error: " ++ str message) in
        tree,ordinary in
    let rec supplied t = match t.CAst.v with
      | Constrexpr.CProdN (_,t) -> supplied t
      | Constrexpr.CHole _ -> false
      | _ -> true in
    let constructors ~explicit = List.for_all (function
      | ((_,_,_,Vernacexpr.Constructors cs),[]) ->
        not explicit || List.for_all (fun (_,(_,ty)) -> supplied ty) cs
      | _ -> false) in
    begin match ast.CAst.v.Vernacexpr.expr,ordinary with
    | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive (Vernacexpr.CoInductive,ds)),_
      when constructors ~explicit:false ds -> ()
    | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive (Vernacexpr.Inductive_kw,ds)),true
      when constructors ~explicit:true ds -> ()
    | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive _),_ ->
      CErrors.user_err ?loc:ast.CAst.loc Pp.(str "Use Structure for a bundle or Inductive with explicit constructor types.")
    | _ -> ()
    end;
    Some (Term_definition.route ast)

let public = Procq.Entry.of_parser "hottm_sentence" { parser_fun=sentence }
let bundles = "HoTTM.Mathematics.BundledUniverses."
let prop = "HoTTM.Foundation.Equality.HProp."
let set = "HoTTM.Foundation.Equality.HSet."
let bare keyword path =
  let open Procq in
  Production.make (Rule.next Rule.stop (Symbol.token (Tok.PKEYWORD keyword)))
    (fun _ loc -> match path with
     | None -> CErrors.user_err ~loc (Pp.str "SProp is not a HoTTM universe.")
     | Some p -> CAst.make ~loc (Constrexpr.CRef (Libnames.qualid_of_string p,None)))

let sort_rule keyword path =
  let open Procq in
  Production.make
    (Rule.next (Rule.next (Rule.next (Rule.next Rule.stop
      (Symbol.token (Tok.PKEYWORD keyword))) (Symbol.token (Tok.PKEYWORD "@{")))
      (Symbol.nterm Constr.universe_name)) (Symbol.token (Tok.PKEYWORD "}")))
    (fun _ u _ _ loc ->
       let level=Glob_term.UNamed u in
       CAst.make ~loc (Constrexpr.CRef (Libnames.qualid_of_string path,Some ([],[level]))))

(* Use a number token only in a level slot. In particular 0 is neither a
   reserved keyword nor an identifier that could be rebound. *)
let zero = Tok.PNUMBER (NumTok.Unsigned.parse_string "0")
let old_level loc =
  CErrors.user_err ~loc (Pp.str "Use 0 for the least universe level. Set denotes the HSet bundle.")
let level_rules =
  let open Procq in
  let single token f =
    Production.make (Rule.next Rule.stop (Symbol.token token)) (fun _ loc -> f loc) in
  [single zero (fun _ -> Constrexpr.CSet);
   single (Tok.PKEYWORD "Set") old_level;
   single (Tok.PKEYWORD "Prop")
     (fun loc -> CErrors.user_err ~loc (Pp.str "Prop is a bundle, not a universe level."))]

(* Rocq 9.1.1 gives reference instances their own local grammar entry.
   Its result type is private. Obtain the native value once from the
   unextended entry, before installing our synchronized guard. This keeps
   the original distinction between levels and qualities on either side
   of the separator, without a cast or a second instance parser. *)
type rejected = |
let quality_guard =
  let open Procq in
  let guard kw stream : rejected =
    match LS.peek kw stream with
    | Some (Tok.KEYWORD "Set") -> old_level (LS.get_loc (LS.count stream) stream)
    | Some (Tok.KEYWORD ("SProp" | "Prop" as sort)) when not !legacy_scheme ->
      let loc = LS.get_loc (LS.count stream) stream in
      CErrors.user_err ~loc Pp.(str sort ++ str " is not a HoTTM universe argument.")
    | _ -> raise Gramlib.Stream.Failure in
  let check = Entry.of_parser "hottm_quality" { parser_fun=guard } in
  let entries = Entry.accumulate_in [Entry.Any Constr.term] in
  match CString.Map.find_opt "univ_level_or_quality" entries with
  | Some [Entry.Any entry] ->
    let bottom = parse_string entry "Set" in
    let level = Production.make (Rule.next Rule.stop (Symbol.token zero))
      (fun _ _ -> bottom) in
    let rule = Production.make (Rule.next Rule.stop (Symbol.nterm check))
      (fun (v : rejected) _ -> match v with _ -> .) in
    ExtendRule (entry, Fresh (Gramlib.Gramext.First,[None,None,[level;rule]]))
  | _ -> CErrors.user_err (Pp.str "Cannot identify the Rocq universe instance grammar.")

let grammar =
  let open Procq in
  let scheme_sort keyword =
    Production.make (Rule.next Rule.stop (Symbol.token (Tok.PKEYWORD keyword)))
      (fun _ loc -> CErrors.user_err ~loc (Pp.str "Request a Type-valued elimination scheme.")) in
  let top=Production.make (Rule.next Rule.stop (Symbol.nterm public)) (fun x _ -> x) in
  let gext_fun () st =
    [quality_guard;
     ExtendRule (Pvernac.Vernac_.main_entry,Fresh (Gramlib.Gramext.First,[None,None,[top]]));
     ExtendRule (Constr.sort_quality_or_set,Reuse (None,List.map scheme_sort ["SProp";"Prop";"Set"]));
     ExtendRule (Constr.universe_name,Reuse (None,level_rules));
     ExtendRule (Constr.term,Reuse (Some "0",[bare "Prop" (Some (prop ^ "HProp"));
                                              bare "Set" (Some (set ^ "HSet"));
                                              bare "SProp" None;
                                              sort_rule "Prop" (prop ^ "HProp");
                                              sort_rule "Set" (set ^ "HSet")]))],st in
  create_grammar_command name {gext_fun;gext_eq=(fun () () -> true)}

let active = Summary.ref ~stage:Summary.Stage.Synterp ~name:"hottm-language" false
(* The ordinary printer shortens the least predicative Type to Set.
   In a HoTTM term the latter would denote a different mathematical object.
   Keep the level explicit and distinguish private elimination sorts in
   diagnostic output. The hooks may survive Undo, the summary flag may not. *)
let () =
  let open Ppconstr in
  (* Rocq tags each level in an instance, successor or maximum. Preserve
     references, comments, spacing, notation and the surrounding boxes. *)
  let rec levels doc =
    let open Pp in
    match repr doc with
    | Ppcmd_tag ("constr.type" as tag, body) when repr body = Ppcmd_string "Set" ->
      unrepr (Ppcmd_tag (tag,str "0"))
    | Ppcmd_tag (tag, body) -> unrepr (Ppcmd_tag (tag,levels body))
    | Ppcmd_box (box, body) -> unrepr (Ppcmd_box (box,levels body))
    | Ppcmd_glue docs -> unrepr (Ppcmd_glue (List.map levels docs))
    | _ -> doc in
  let rec render sep after prec c =
    let atom s = Pp.(sep () ++ str s) in
    match c.CAst.v with
    | Constrexpr.CSort (None,Glob_term.UNamed [Constrexpr.CSet,0]) -> atom "Type@{0}"
    | Constrexpr.CSort (None,Glob_term.UNamed [Constrexpr.CProp,0]) -> atom "<Rocq.Prop>"
    | Constrexpr.CSort (None,Glob_term.UNamed [Constrexpr.CSProp,0]) -> atom "<Rocq.SProp>"
    | _ -> modular_constr_pr render sep after prec c in
  let print default prec env sigma c =
    if not !active then default env sigma c else
    levels (match c.CAst.v with
      | Constrexpr.CAppExpl (_,[]) -> default env sigma c
      | _ -> render Pp.mt None prec c) in
  set_term_pr {
    pr_constr_expr=print default_term_pr.pr_constr_expr lsimpleconstr;
    pr_lconstr_expr=print default_term_pr.pr_lconstr_expr ltop;
    pr_constr_pattern_expr=print default_term_pr.pr_constr_pattern_expr lsimpleconstr;
    pr_lconstr_pattern_expr=print default_term_pr.pr_lconstr_pattern_expr ltop;
  }

let enable () =
  if not !active then begin
    Procq.extend_grammar_command grammar ();
    active:=true
  end
let syntax = Libobject.declare_object
    (Libobject.superglobal_object_nodischarge ~stage:Summary.Stage.Synterp name
       ~cache:enable ~subst:(Some snd))
let () = Mltop.declare_cache_obj (fun () -> Lib.add_leaf (syntax ())) name

(* Packing is confined to an explicitly expected bundle. The only search
   is structural descent through functions and equality. All candidates,
   including their universe constraints, go through Rocq's type checker. *)
module E = EConstr
let locate path = Nametab.locate (Libnames.qualid_of_string path)
let is env sigma t path =
  match E.kind sigma t with
  | Constr.Ind _ | Constr.Const _ | Constr.Construct _ -> E.isRefX env sigma (locate path) t
  | _ -> false
let use env sigma path args =
  let sigma,fn=E.fresh_global env sigma (locate path) in
  let term=match args with [] -> fn | _ -> E.mkApp (fn,Array.of_list args) in
  let sigma,_=Typing.type_of env sigma term in
  sigma,term

type level = Proposition | Set
let eq = "HoTTM.Foundation.Equality.eq"
let quotient = "HoTTM.Foundation.Quotient."
let rec evidence env sigma kind t =
  let app=use env sigma in
  let h,args=E.decompose_app_list sigma t in
  match kind,E.kind sigma t,args with
  | Proposition,_,[p] when is env sigma h (prop ^ "carrier") -> app (prop ^ "witness") [p]
  | Set,_,[s] when is env sigma h (set ^ "carrier") -> app (set ^ "witness") [s]
  | Set,_,[] when is env sigma h (prop ^ "HProp") -> app (bundles ^ "hprop_is_set") []
  | Set,_,[a;x;y] when is env sigma h eq && is env sigma a (set ^ "HSet") ->
    app (bundles ^ "hset_is_groupoid") [x;y]
  | Proposition,_,[a;x;y] when is env sigma h eq ->
    let sigma,sets=evidence env sigma Set a in
    sigma,E.mkApp (sets,[|x;y|])
  | _,Constr.Prod (na,a,b),_ ->
    let local=E.push_rel (Context.Rel.Declaration.LocalAssum (na,a)) env in
    let sigma,w=evidence local sigma kind b in
    let path=match kind with
      | Proposition -> "HoTTM.Foundation.Logic.prop_valued_pi_is_prop"
      | Set -> quotient ^ "forall_is_set" in
    use env sigma path [a;E.mkLambda (na,a,b);E.mkLambda (na,a,w)]
  | Set,_,_ ->
    let sigma,w=evidence env sigma Proposition t in
    use env sigma (quotient ^ "prop_is_set") [t;w]
  | _ -> raise Not_found

(* A bare Require activates the language even when the owner module's
   exported coercions have not been imported. Use the same projections in
   that case. Never guess the bundle of an unresolved input. *)
let carrier env sigma term inferred =
  let owner =
    if is env sigma inferred (prop ^ "HProp") then prop
    else if is env sigma inferred (set ^ "HSet") then set
    else raise Not_found in
  use env sigma (owner ^ "carrier") [term]

let pack env sigma ~flags:_ term ~inferred ~expected =
  try match expected with
  | Coercion.Product -> None
  | Coercion.Sort ->
    let sigma,t=carrier env sigma term inferred in
    let sigma,ty=Typing.type_of env sigma t in
    Some (sigma,t,ty)
  | Coercion.Type goal ->
    let sigma,t =
      if E.isSort sigma goal then carrier env sigma term inferred
      else if is env sigma goal (set ^ "HSet") && is env sigma inferred (prop ^ "HProp") then
        use env sigma (bundles ^ "set_of_prop") [term]
      else
        let kind,ctor=
          if is env sigma goal (set ^ "HSet") then Set,set ^ "Build_HSet"
          else if is env sigma goal (prop ^ "HProp") then Proposition,prop ^ "Build_HProp"
          else raise Not_found in
        if not (E.isSort sigma inferred) then raise Not_found;
        let sigma,w=evidence env sigma kind term in
        use env sigma ctor [term;w] in
    let sigma=Typing.check env sigma t goal in
    Some (sigma,t,goal)
  with e when CErrors.noncritical e -> None

let () = Coercion.register_hook ~name pack
let packing = Libobject.declare_object
    (Libobject.superglobal_object_nodischarge (name ^ ".packing")
       ~cache:(fun () -> Coercion.activate_hook ~name) ~subst:(Some snd))
let () = Mltop.declare_cache_obj (fun () -> Lib.add_leaf (packing ())) name
