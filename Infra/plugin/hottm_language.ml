(* The public entry controls author-written sentences only. Generated
   declarations continue through vernac_control, which stays unchanged. *)
module LS = Gramlib.LStream
let name = "HoTTM.language"
let () = Mltop.add_known_module name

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
      | "Inductive" -> Some (k,"Higher")
      | "Fail" | "Time" | "Succeed" | "Local" | "Global" | "Program"
      | "Monomorphic" | "Polymorphic" -> find (k+1)
      | "Timeout" | "Redirect" -> find (k+2)
      | "#[" -> attributes 1 (k+1)
      | _ -> None end
    | _ -> None in
  find 0

let sentence kw stream =
  match LS.peek kw stream with
  | None | Some Tok.EOI -> LS.junk kw stream; None
  | Some _ ->
    let edit=head kw stream in
    let start=LS.count stream in
    let view edit =
      let pos=ref 0 in
      let copy kw =
        let k= !pos in
        incr pos;
        let j=match edit with Some (i,_) when k>i -> k-1 | _ -> k in
        let orig=LS.peek_nth kw j stream in
        let token=match edit with
          | Some (i,prefix) when k=i -> Tok.IDENT prefix
          | Some (i,_) when k=i+1 -> Tok.IDENT "Inductive"
          | _ -> orig in
        Some (token,LS.get_loc (start+j) stream) in
      LS.from ~loc:(LS.current_loc stream) copy in
    let parse=Procq.Entry.parse_token_stream Pvernac.Vernac_.vernac_control in
    let ordinary decls = List.for_all (function
      | ((_,_,_,Vernacexpr.Constructors _),_) -> true | _ -> false) decls in
    let mutual ast = match ast.CAst.v.Vernacexpr.expr with
      | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive
          (Vernacexpr.Inductive_kw,(_::_::_ as ds))) -> ordinary ds
      | _ -> false in
    (* For an ordinary mutual block let Rocq check positivity across all
       the families at once. Do not admit a record or a single-family
       bypass when the public grammar reports an error. *)
    let ast=match edit with
      | None -> parse stream
      | Some (_,prefix) ->
        let input=view edit in
        let tree,count=try
          let tree=parse input in tree,LS.count input - 1
        with e when CErrors.noncritical e && String.equal prefix "Higher" ->
          let original=Exninfo.capture e in
          let native=view None in
          let tree=try parse native with ex when CErrors.noncritical ex -> Exninfo.iraise original in
          if not (mutual tree) then Exninfo.iraise original;
          tree,LS.count native in
        LS.njunk kw count stream;tree in
    begin match ast.CAst.v.Vernacexpr.expr with
    | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive (Vernacexpr.CoInductive,decls))
        when ordinary decls -> ()
    | _ when mutual ast -> ()
    | Vernacexpr.VernacSynPure (Vernacexpr.VernacInductive _) ->
      CErrors.user_err ?loc:ast.CAst.loc Pp.(str "Use Structure for a bundle or Inductive for constructors.")
    | _ -> ()
    end;
    Some ast

let public = Procq.Entry.of_parser "hottm_sentence" { parser_fun=sentence }
let bundles = "HoTTM.Mathematics.BundledUniverses."
let prop = "HoTTM.Foundation.Logic.HProp."
let set = bundles ^ "HSet."
let sort_rule keyword path =
  let open Procq in
  Production.make
    (Rule.next (Rule.next (Rule.next (Rule.next Rule.stop
      (Symbol.token (Tok.PKEYWORD keyword))) (Symbol.token (Tok.PKEYWORD "@{")))
      (Symbol.nterm Constr.ident)) (Symbol.token (Tok.PKEYWORD "}")))
    (fun _ id _ _ loc ->
       let level=Glob_term.UNamed (Constrexpr.CType (Libnames.qualid_of_ident id)) in
       CAst.make ~loc (Constrexpr.CRef (Libnames.qualid_of_string path,Some ([],[level]))))

let grammar =
  let open Procq in
  let top=Production.make (Rule.next Rule.stop (Symbol.nterm public)) (fun x _ -> x) in
  let gext_fun () st =
    [ExtendRule (Pvernac.Vernac_.main_entry,Fresh (Gramlib.Gramext.First,[None,None,[top]]));
     ExtendRule (Constr.term,Reuse (Some "0",[sort_rule "Prop" (prop ^ "HProp");
                                              sort_rule "Set" (set ^ "HSet")]))],st in
  create_grammar_command name {gext_fun;gext_eq=(fun () () -> true)}

let active = Summary.ref ~stage:Summary.Stage.Synterp ~name:"hottm-language" false
let enable () =
  if not !active then begin
    Procq.extend_grammar_command grammar ();
    active:=true
  end
let syntax = Libobject.declare_object
    (Libobject.global_object_nodischarge ~stage:Summary.Stage.Synterp name
       ~cache:enable ~subst:(Some snd))
let () = Mltop.declare_cache_obj (fun () -> Lib.add_leaf (syntax ())) name

(* Packing is confined to an explicitly expected bundle. The only search
   is structural descent through functions and equality. All candidates,
   including their universe constraints, go through Rocq's type checker. *)
module E = EConstr
let locate path = Nametab.locate (Libnames.qualid_of_string path)
let is env sigma t path = E.isRefX env sigma (locate path) t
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

let pack env sigma ~flags:_ term ~inferred ~expected =
  match expected with
  | Coercion.Sort | Coercion.Product -> None
  | Coercion.Type goal -> try
    let sigma,t =
      if is env sigma goal (set ^ "HSet") && is env sigma inferred (prop ^ "HProp") then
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
    (Libobject.global_object_nodischarge (name ^ ".packing")
       ~cache:(fun () -> Coercion.activate_hook ~name) ~subst:(Some snd))
let () = Mltop.declare_cache_obj (fun () -> Lib.add_leaf (packing ())) name
