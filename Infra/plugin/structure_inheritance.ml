(* Expand only registered, fully applied structure coercions. The parent
   name is in scope during elaboration. Only stored fields reach Rocq's
   inductive, and an ordinary transparent definition rebuilds the parent. *)
open Names
open Constrexpr
open Vernacexpr
open Structures.Structure

let field_name = function
  | AssumExpr (n, _, _) | DefExpr (n, _, _, _) -> n

(* Normalize named and positional arguments in the parent's parameter
   order. An omitted implicit is inferred again by the child elaborator. *)
let arguments r args =
  let named, positional = List.partition (fun (_,n) -> Option.has_some n) args in
  let statuses = Impargs.select_stronger_impargs
    (Impargs.implicits_of_global (GlobRef.IndRef r.name)) in
  let rec collect i named positional acc =
    if i = r.nparams then
      match named,positional with [],[] -> Some (List.rev acc) | _ -> None
    else
      let status = Stdlib.Option.join (List.nth_opt statuses i) in
      if Impargs.is_status_implicit status then
        let given,rest = List.partition (fun (_,n) ->
          Impargs.match_implicit status (Option.get n).CAst.v) named in
        match given with
        | [(v,_)] -> collect (i+1) rest positional (v::acc)
        | [] when positional <> [] || Impargs.maximal_insertion_of status ->
          collect (i+1) rest positional (CAst.make (CHole None)::acc)
        | _ -> None
      else match positional with
        | (v,_)::rest -> collect (i+1) named rest (v::acc)
        | [] -> None in
  collect 0 named positional []

let parent bound t =
  let head = match t.CAst.v with
    | CRef (q,u) -> Some (q,u,fun r -> arguments r [])
    | CAppExpl ((q,u),args) ->
      Some (q,u,fun r -> if List.length args = r.nparams then Some args else None)
    | CApp ({ CAst.v = CRef (q,u); _ }, args) -> Some (q,u,fun r -> arguments r args)
    | _ -> None in
  Option.bind head (fun (q,u,apply) ->
    if Libnames.qualid_is_ident q && Id.Set.mem (Libnames.qualid_basename q) bound then None
    else
      try match Smartlocate.global_of_extended_global (Nametab.locate_extended q) with
        | Some (GlobRef.IndRef ind) when Structure_literal.is_owner ind ->
          let r = Structures.Structure.find ind in
          Option.map (fun args -> r,u,args) (apply r)
        | _ -> None
      with Not_found -> None)

let projection_id p = match p.proj_name with
  | Name id -> id
  | Anonymous -> CErrors.user_err Pp.(str "Cannot flatten an anonymous parent field.")

(* Detyping a product for display drops a binder name when its body does
   not depend on it. An implicit name is still part of the calling
   convention, and Arguments may have changed it. Detype the argument
   context with those names in place, before substituting parent arguments. *)
let detype_field env sigma avoid statuses ty =
  (* Expose just the prefix through the last implicit. A transparent
     abbreviation or a let can hide products from extern_glob_type. *)
  let _,rev_prefix = CList.split_when Impargs.is_status_implicit (List.rev statuses) in
  let args,body = Reductionops.whd_decompose_prod_n env sigma (List.length rev_prefix)
    (EConstr.of_constr ty) in
  let bind (avoid,ctx) (na,t) status =
    let name = match status with
      | Some { Impargs.impl_pos = (name,_,_); _ } -> name
      | None -> na.Context.binder_name in
    let name,avoid = match name with
      | Anonymous -> Anonymous,avoid
      | Name id ->
        let id = Namegen.next_ident_away id avoid in
        Name id,Id.Set.add id avoid in
    let decl = Context.Rel.Declaration.LocalAssum (Context.map_annot (fun _ -> name) na,t) in
    avoid,decl :: ctx in
  let avoid,ctx = List.fold_left2 bind (avoid,[]) (List.rev args) (List.rev rev_prefix) in
  let avoid = Namegen.Generator.fresh, Nameops.Fresh.of_set avoid in
  let binders = Detyping.detype_rel_context Detyping.Later None ~avoid ([],env) sigma ctx in
  let body = Detyping.detype Detyping.Later ~avoid (EConstr.push_rel_context ctx env)
    sigma body in
  List.fold_right (fun (na,r,k,_,t) body ->
    DAst.make (Glob_term.GProd (na,r,k,t,body))) binders body

(* Infer an alias's type from the field. Repeating the field type would
   allocate fresh universes. A bare @field would lose implicit arguments.
   Give Rocq just the binder skeleton through the last implicit. *)
let alias_type statuses =
  let _,rev_prefix = CList.split_when Impargs.is_status_implicit (List.rev statuses) in
  let hole = CAst.make (CHole None) in
  (* Even an explicit binder must be named so later holes may depend on it. *)
  let avoid = List.fold_left (fun ids -> function
    | Some { Impargs.impl_pos = (Name id,_,_); _ } -> Id.Set.add id ids
    | _ -> ids) Id.Set.empty rev_prefix in
  let bind (avoid,body) status =
    let name = match status with
      | Some { Impargs.impl_pos = (Name id,_,_); _ } -> id
      | _ -> Namegen.next_ident_away (Id.of_string "arg") avoid in
    let kind = Default (Impargs.binding_kind_of_status status) in
    Id.Set.add name avoid,Constrexpr_ops.mkProdC ([CAst.make (Name name)],kind,hole,body) in
  match rev_prefix with
  | [] -> None
  | _ -> Some (snd (List.fold_left bind (avoid,hole) rev_prefix))

(* The parent application is replayed under the new fields. Do not let a
   rename turn a global argument into a dependency on a preceding field. *)
let check_capture env sigma names t =
  (* A notation can bind a name, as in a dependent product. Ask Rocq to
     resolve its scope only when a candidate collision occurs. *)
  let free = lazy (
    let ltacvars = { Constrintern.empty_ltac_sign with ltac_vars=names } in
    Glob_ops.free_glob_vars
      (Constrintern.intern_gen Pretyping.IsType env sigma ~strict_check:false ~ltacvars t)) in
  let rec check bound () c =
    (match c.CAst.v with
     | CRef (q,_) | CAppExpl ((q,_),_) when Libnames.qualid_is_ident q ->
       let id = Libnames.qualid_basename q in
       if Id.Set.mem id bound && Id.Set.mem id (Lazy.force free) then CErrors.user_err ?loc:q.CAst.loc
         Pp.(str "Inherited name " ++ Id.print id ++ str " shadows the parent application. " ++
             str "Qualify the reference or choose a different field name.")
     | _ -> ());
    Constrexpr_ops.fold_constr_expr_with_binders Id.Set.remove check bound () c in
  check names () t

(* A public name can recur only in *different* explicit parent lists.
   The principal argument and the parent's own parameters do not belong
   to the calling convention of the inherited operation. *)
type source = {
  slot : Name.t;
  projection : Constant.t;
  listed : bool;
  statuses : Impargs.implicit_status list;
}

let origin s = s.slot,s.projection

let implicits statuses =
  List.mapi (fun i -> Option.map (fun (s : Impargs.implicit_status_info) ->
    let name,_,_ = s.impl_pos in i,name,s.impl_max)) statuses
  |> List.filter_map Fun.id

let print_origin (slot,c) =
  let avoid = Id.Set.singleton (Label.to_id (Constant.label c)) in
  Pp.(Name.print slot ++ str " (" ++
      Libnames.pr_qualid (Nametab.shortest_qualid_of_global avoid (GlobRef.ConstRef c)) ++ str ")")

let conflict ?loc id a b reason =
  let open Pp in
  CErrors.user_err ?loc
    (str "Cannot share " ++ Id.print id ++ str " between " ++ print_origin a ++ str " and " ++
     print_origin b ++ str ": " ++ reason ++ str ". " ++
     str "Use different public names with ::= to keep the fields separate.")

(* This private argument exists only during elaboration of a reconstructed
   parent. At this position Rocq has already substituted its parameters
   and preceding fields in the constructor domain. Return the very same
   local variable, checking conversion rather than accepting a coercion or
   one-way cumulativity. No term syntax or kernel constant is introduced. *)
type field_origin = Name.t * Constant.t
let shared_argument : (unit, Id.t * field_origin * field_origin, unit) Genarg.genarg_type = Genarg.create_arg "hottm_shared_field"

let () =
  let check ?loc ~poly:_ genv sigma expected (id,a,b) =
    let env = GlobEnv.env genv in
    let index,_,_ = Termops.lookup_rel_id id (Environ.rel_context env) in
    let j = Retyping.get_judgment_of env sigma (EConstr.mkRel index) in
    match expected with
    | None -> conflict ?loc id a b (Pp.str "missing parent constructor domain")
    | Some ty ->
      let sigma =
        try Evarconv.unify env sigma Conversion.CONV j.uj_type ty
        with Pretype_errors.PretypeError _ ->
          let types () =
            let print = Printer.pr_letype_env env sigma in
            Pp.(print j.uj_type ++ str " and " ++ print ty) in
          let types = if EConstr.isSort sigma ty then
              Flags.with_option Constrextern.print_universes types ()
            else types () in
          conflict ?loc id a b Pp.(str "incompatible dependent types " ++ types) in
      j,sigma in
  GlobEnv.register_constr_interp0 shared_argument check

(* A later field can depend on a shared operation before Rocq reaches
   the reconstructed parent. Preserve its own diagnostic and identify the
   outstanding intersections while that parent's fields are in scope. *)
let explain_dependencies origins (env,sigma,error) info =
  let open Pp in
  let bound = function
    | Anonymous -> false
    | Name id ->
      try ignore (Termops.lookup_rel_id id (Environ.rel_context env)); true
      with Not_found -> false in
  let pending (id,paths) = match paths with
    | (slot,_ as first)::rest when bound slot ->
      (match List.find_opt (fun (name,_) -> not (bound name)) rest with
       | None -> None
       | Some next -> Some (Id.print id ++ str " from " ++ print_origin first ++
           str " and " ++ print_origin next))
    | _ -> None in
  match List.filter_map pending (Id.Map.bindings origins) with
  | [] -> Exninfo.iraise (Pretype_errors.PretypeError (env,sigma,error),info)
  | paths ->
    CErrors.user_err ~info (Himsg.explain_pretype_error env sigma error ++ fnl () ++
      str "Check dependencies of shared fields: " ++ prlist_with_sep pr_comma Fun.id paths ++
      str ". Use distinct public names with ::= to separate them.")

(* Detype the checked telescope, not the original notation. Keep parameter
   placeholders distinct from both the receiving context and inner binders. *)
let expand avoid specs aliases sources (r,u,args) name t attr =
  let env = Global.env () in
  let mib,mip = Inductive.lookup_mind_specif env r.name in
  let sigma,instance,_,_ = Derive_inductive_predicates.source_universes env mib.mind_universes in
  let ctx = Vars.subst_instance_context instance (fst mip.mind_nf_lc.(0)) in
  let fields = List.filter (fun p -> p.proj_true) r.projections in
  let names = Inherited_fields.resolve (List.map projection_id fields) specs in
  let ids = List.map (fun (id,_,_) -> id) names in
  let introduced = List.fold_left (fun s (id,alias,_) ->
    Option.fold_left (fun s id -> Id.Set.add id s) (Id.Set.add id s) alias) Id.Set.empty names in
  if specs <> [] then check_capture env sigma (Id.Set.diff introduced avoid) t;
  let avoid = Id.Set.union avoid introduced in
  let avoid = List.fold_left (fun acc arg ->
    Id.Set.union acc (Constrexpr_ops.names_of_constr_expr arg)) avoid args in
  let avoid,params = List.fold_left_map (fun avoid arg ->
    let id = Namegen.next_name_away (Name (Id.of_string "parent_arg")) avoid in
    Id.Set.add id avoid, (id,arg)) avoid args in
  let rec replace subst c = match c.CAst.v with
    | CRef (q,None) when Libnames.qualid_is_ident q ->
      Option.default c (Id.Map.find_opt (Libnames.qualid_basename q) subst)
    | _ -> Constrexpr_ops.map_constr_expr_with_binders Id.Map.remove replace subst c in
  let subst = List.fold_left (fun m (id,x) -> Id.Map.add id x m) Id.Map.empty params in
  (* Constructor types already contain every argument, even for fields
     whose projection installs implicit arguments. *)
  let explicit id = CAst.make (CAppExpl ((Libnames.qualid_of_ident id,None),[])) in
  let subst = List.fold_left (fun m id -> Id.Map.add id (explicit id) m) subst ids in
  let externalize statuses ty =
    let vars,univs = Constrextern.extern_env env sigma in
    let vars = Id.Set.union vars avoid in
    let term = detype_field env sigma vars statuses ty in
    let impargs = List.map Impargs.binding_kind_of_status statuses in
    replace subst (Constrextern.extern_glob_type ~impargs (vars,univs) term) in
  let externalize statuses ty =
    Flags.without_option Constrextern.print_universes
      (Flags.with_option Flags.raw_print (externalize statuses)) ty in
  let rec open_fields subst ps names = function
    | [] -> []
    | Context.Rel.Declaration.LocalDef (_,b,_) :: rest ->
      open_fields (Vars.substl subst b :: subst) ps names rest
    | Context.Rel.Declaration.LocalAssum (_,ty) :: rest ->
      let p = List.hd ps in
      let id,alias,loc = List.hd names in
      let projection = match p.proj_body with
        | Some c -> c
        | None -> CErrors.user_err Pp.(str "Missing parent projection " ++ Id.print id ++ str ".") in
      let gr = GlobRef.ConstRef projection in
      let statuses = Impargs.select_stronger_impargs (Impargs.implicits_of_global gr)
        |> CList.skipn_at_best (r.nparams + 1) in
      let source = {slot=name.CAst.v; projection; listed=specs <> []; statuses} in
      let previous = Option.default [] (Id.Map.find_opt id !sources) in
      let fail other msg = conflict ?loc id (origin other) (origin source) (Pp.str msg) in
      sources := Id.Map.add id (source :: previous) !sources;
      let flags = { rfu_attrs=[]; rfu_instance=NoInstance; rfu_priority=None; rfu_notation=[];
        rfu_coercion=NoCoercion } in
      let stored = match previous with
        | [] ->
          let ty = externalize statuses (Vars.substl subst ty) in
          [AssumExpr (CAst.make ?loc (Name id),[],ty),flags]
        | other::_ ->
          if Name.equal other.slot source.slot then
            fail other "duplicate public name within one parent";
          if not (source.listed && other.listed) then
            fail other "sharing requires two explicit field lists";
          if implicits statuses <> implicits other.statuses then
            fail other "incompatible implicit argument positions, names or insertion modes";
          [] in
      let local = match alias with
        | None -> []
        | Some label ->
          aliases := Id.Set.add label !aliases;
          [DefExpr (CAst.make (Name label),[],explicit id,alias_type statuses),
           flags] in
      stored @ local @ open_fields (Constr.mkVar id :: subst) (List.tl ps) (List.tl names) rest in
  let ctx = CList.skipn r.nparams (List.rev ctx) in
  let flat = open_fields (List.rev_map (fun (id,_) -> Constr.mkVar id) params) fields names ctx in
  let ctor = Libnames.qualid_of_path (Nametab.path_of_global (GlobRef.ConstructRef (r.name,1))) in
  (* Wait for the entire inventory so even the first parent gets a
     conversion check, and a coercion requested by either parent survives. *)
  let finish () =
    let argument (id,_,loc) =
      match List.rev (Id.Map.find id !sources) with
      | a::b::rest ->
        let other = if Name.equal a.slot name.v then b else
          List.find (fun s -> Name.equal s.slot name.v) (b::rest) in
        let arg = Genarg.in_gen (Genarg.glbwit shared_argument) (id,origin a,origin other) in
        CAst.make ?loc (CGenargGlob arg)
      | _ -> explicit id in
    let coercion = function
      | (AssumExpr ({CAst.v=Name id;_},_,_) as d,a)
        when List.exists (fun s -> Coercionops.coercion_exists (GlobRef.ConstRef s.projection))
          (Id.Map.find id !sources) -> d,{a with rfu_coercion=AddCoercion}
      | field -> field in
    let body = CAst.make (CAppExpl ((ctor,u),args @ List.map argument names)) in
    List.map coercion flat @ [DefExpr (name,[],body,Some t),attr] in
  flat,finish

(* Bind inherited names to projections while elaborating the remaining
   fields. These local definitions are erased by declare_flat, so
   neither the constructor nor the predicates duplicate the parent's data. *)
let fixed_fields sources n r flat attr =
  let receiver = match n.CAst.v with Name id -> id | Anonymous -> assert false in
  let project = function
    | AssumExpr (({CAst.v=Name id;_} as label),_,_),flags ->
      let source = List.hd (Id.Map.find id sources) in
      let path = Nametab.path_of_global (GlobRef.ConstRef source.projection) in
      let params = List.init r.nparams (fun _ -> CAst.make (CHole None)) in
      let arg = CAst.make (CRef (Libnames.qualid_of_ident receiver,None)) in
      let body = CAst.make (CAppExpl ((Libnames.qualid_of_path path,None),params @ [arg])) in
      DefExpr (label,[],body,alias_type source.statuses),flags
    | field -> field in
  (* A parent's where-clauses start after all its names are in scope. *)
  match List.rev_map project flat with
  | (d,a)::rest -> List.rev ((d,{a with rfu_notation=attr.rfu_notation})::rest)
  | [] -> assert false

(* Moving a parent into the parameter telescope must neither drop a
   dependency on a stored field nor bind a formerly free identifier. *)
let independent_prefix fields i receiver t =
  let names = Constrexpr_ops.names_of_constr_expr t in
  List.for_all (function
    | AssumExpr ({CAst.v=Name id;_},bs,ty),a ->
      let ty = if bs = [] then ty else CAst.make (CProdN (bs,ty)) in
      not (Id.Set.mem id names) && a.rfu_notation = [] &&
      not (Id.Set.mem receiver (Constrexpr_ops.names_of_constr_expr ty))
    | _ -> false) (CList.firstn i fields)

let flatten companion aliases origins (((decl,((bs,more) as params),sort,body),nots) as original) =
  match body with
  | Constructors _ -> original
  | RecordDecl (ctor,fields,record) ->
    let names = Constrexpr_ops.names_of_local_binders (bs @ Option.default [] more) in
    let add set n = match n.CAst.v with
      | Anonymous -> set
      | Name id ->
        if Id.Set.mem id set then CErrors.user_err ?loc:n.loc
          Pp.(str "Prod Inductive field collision: " ++ Id.print id ++ str ".");
        Id.Set.add id set in
    let seen = ref (List.fold_left add Id.Set.empty names) in
    let sources = ref Id.Map.empty in
    let parents = ref [] in
    let field i (d,a) =
      (match d with
       | DefExpr (n,_,_,_) -> CErrors.user_err ?loc:n.loc
           Pp.(str "Prod Inductive expects stored fields, not local definitions.")
       | AssumExpr _ -> ());
      let opts,attrs = List.partition (fun x -> fst x.CAst.v = "unflatten") a.rfu_attrs in
      let specs,attrs = List.partition (fun x -> fst x.CAst.v = "fields") attrs in
      let a = {a with rfu_attrs=attrs} in
      let found = match d,a.rfu_coercion with
        | AssumExpr (n,[],t),AddCoercion -> Option.map (fun p -> p,n,t) (parent !seen t)
        | _ -> None in
      let flat,finish = match opts,found with
        | [],Some (((r,_,_) as p),n,t) ->
          let flat,finish = expand !seen specs aliases sources p n t a in
          parents := (i,n,t,r,flat,a) :: !parents;
          flat,finish
        | _ when specs <> [] -> CErrors.user_err ?loc:(field_name d).loc
           Pp.(str "An inherited field list requires a registered, fully applied structure coercion.")
        | [],None | [{CAst.v=(_,Attributes.VernacFlagEmpty);_}],Some _ -> [],(fun () -> [d,a])
        | _ -> CErrors.user_err ?loc:(field_name d).loc
           Pp.(str "#[unflatten] requires a registered, fully applied structure coercion.") in
      List.iter (fun (d,_) -> seen := add !seen (field_name d)) flat;
      seen := add !seen (field_name d);
      finish in
    let groups = List.mapi field fields in
    (match !parents,decl with
     | [i,({CAst.v=Name receiver;_} as n),t,r,flat,a],(coercion,(name,u))
       when List.length groups > 1 && independent_prefix fields i receiver t ->
       let id = Id.of_string (Id.to_string name.CAst.v ^ "Structure") in
       let local_conflict = Id.Set.mem id !seen ||
         (match ctor with Some c -> Id.equal c.CAst.v id | None -> false) in
       let fixed () =
         let name = CAst.make id in
         let binder = CLocalAssum ([n],None,Default Glob_term.Explicit,t) in
         let params = bs @ [binder],more in
         let fields = List.mapi (fun j finish ->
           if i = j then fixed_fields !sources n r flat a else finish ()) groups
           |> List.concat in
         let aliases = List.fold_left (fun ids (d,_) -> match (field_name d).v with
           | Name id -> Id.Set.add id ids | Anonymous -> ids) Id.Set.empty flat in
         aliases,(((coercion,(name,u)),params,sort,RecordDecl (ctor,fields,record)),nots) in
       companion := Some (id,local_conflict,fixed)
     | _ -> ());

    origins := Id.Map.map (List.rev_map origin) !sources;
    (decl,params,sort,RecordDecl (ctor,List.concat_map (fun finish -> finish ()) groups,record)),nots

(* The original constructor lives under [self; parameters; fields].
   Interpret its checked definitions under [parameters; receiver] instead.
   Each stored field becomes an application of its native projection. A
   later definition may use earlier parent values as well as local aliases.
   Keep the very same universe instance used to check the telescope. *)
let declare_parents ind entry info fields flags projections =
  let open Record in
  let open Constr in
  let _,mip = Global.lookup_inductive ind in
  let instance,univs = match entry.RecordEntry.ubinders with
    | UState.Polymorphic_entry ctx,_ as u -> UVars.UContext.instance ctx,u
    | UState.Monomorphic_entry _,_ ->
      UVars.Instance.empty,(UState.Monomorphic_entry Univ.ContextSet.empty,UnivNames.empty_binders) in
  let params = entry.mie.mind_entry_params in
  let self = mkIndU (ind,instance) in
  let ty = Term.applist (self,Context.Rel.instance_list mkRel 0 params) in
  let x = Context.make_annot (Name info.RecordEntry.inhabitant_id)
    (Inductive.relevance_of_ind_body mip instance) in
  let args = Context.Rel.instance_list mkRel 1 params @ [mkRel 1] in
  let subst = List.mapi (fun i _ -> mkRel (i+2)) params @ [self] in
  let rec walk subst ps parents = function
    | [] -> List.rev parents
    | (Context.Rel.Declaration.LocalAssum (n,_),_,_) :: rest ->
      let projection = match (List.hd ps).proj_body with
        | Some c -> Term.applist (mkConstU (c,instance),args)
        | None -> CErrors.user_err Pp.(str "Missing stored projection " ++ Name.print n.binder_name ++ str ".") in
      walk (projection::subst) (List.tl ps) parents rest
    | (Context.Rel.Declaration.LocalDef (n,v,t),flags,loc) :: rest ->
      let value = Vars.substl subst v in
      let parents = match n.binder_name,flags.Data.pf_coercion with
        | Anonymous,_ | _,None -> parents (* no public parent name *)
        | Name name,Some {coe_local=local; coe_reversible=reversible} ->
          let body = Term.it_mkLambda_or_LetIn (mkLambda (x,ty,value)) params in
          let types = Term.it_mkProd_or_LetIn (mkProd (x,ty,Vars.substl subst t)) params in
          let def = Declare.definition_entry ~univs ~types body in
          let c = Declare.declare_constant ?loc ~name ~kind:Decls.(IsDefinition Definition)
            (Declare.DefinitionEntry def) in
          Declare.definition_message name;
          let source = ComCoercion.class_of_global (GlobRef.IndRef ind) in
          ComCoercion.try_add_new_coercion_with_source (GlobRef.ConstRef c)
            ~local ~reversible ~source;
          c :: parents in
      walk (value::subst) ps parents rest in
  let fields = List.map2 (fun (d,loc) f -> d,f,loc)
    (List.rev (List.combine fields info.fieldlocs)) flags in
  Structure_query.register_parents ind (walk subst projections [] fields)

(* A section parameter can occur solely in a parent application, e.g.
   Parent A when none of Parent's stored fields use A. Rocq infers section
   dependencies from the syntax of the arity and constructor. Keep such
   parameters in a beta-convertible arity so End still generalizes them,
   without touching a field type or adding a constructor binder. *)
let retain_section_parameters params original flat arity =
  if not (Lib.sections_are_opened ()) then arity else
  let env = Global.env () in
  let vars = Environ.global_vars_set env in
  let retained = Environ.really_needed env (Id.Set.union (vars flat)
    (vars (Term.it_mkProd_or_LetIn arity params))) in
  let missing = Id.Set.diff (Environ.really_needed env (vars original)) retained in
  Id.Set.fold (fun id body ->
    match Environ.lookup_named id env with
    | Context.Named.Declaration.LocalDef _ -> body
    | Context.Named.Declaration.LocalAssum (n,t) ->
      let binder = Context.map_annot (fun _ -> Anonymous) n in
      Constr.mkApp (Constr.mkLambda (binder,t,Vars.lift 1 body),[|Constr.mkVar id|]))
    missing arity

(* Let Rocq check all field dependencies and shared arguments first.
   Source definitions are rejected by flatten, so every let in this
   telescope is temporary. Substitute only at the telescope spine. *)
let declare_flat ~atts kind ds aliases =
  let open Entries in
  let open Record in
  let decl = match Vernacentries.preprocess_inductive_decl ~atts kind ds with
    | Record {flags; udecl; kind; primitive_proj; records} ->
      if Dumpglob.dump () then List.iter (fun { Ast.name; cfs; _ } ->
        Dumpglob.dump_definition name false "rec";
        List.iter (fun (d,_,_) ->
          let n = field_name d in
          match n.v with
          | Name id when not (Id.Set.mem id aliases) ->
            let kind = match d with DefExpr _ -> "def" | AssumExpr _ -> "proj" in
            Dumpglob.dump_definition (CAst.make ?loc:n.loc id) false kind
          | _ -> ()) cfs) records;
      Record.interp_structure ~flags udecl kind ~primitive_proj records
    | _ -> assert false in
  match decl.entry.mie.mind_entry_inds,decl.entry.ind_infos,decl.records with
  | [ind],[info],[data] ->
    let original = List.hd ind.mind_entry_lc in
    let fields,_ = Term.decompose_prod_decls original in
    let keep fields xs = List.filter_map (fun (field,x) ->
      if Context.Rel.Declaration.is_local_def field then None else Some x)
      (List.combine fields xs) in
    let rec erase depth c = match Constr.kind c with
      | Constr.Prod (n,t,b) -> Constr.mkProd (n,t,erase (depth+1) b)
      | Constr.LetIn (_,v,t,b) ->
        (* The predicate guard will no longer see a removed field type. *)
        if not (Vars.noccurn depth t) then
          Derive_inductive_predicates.error (Pp.str "recursive constructor fields are unsupported.");
        erase depth (Vars.subst1 v b)
      | _ -> c in
    let params = decl.entry.mie.mind_entry_params in
    let flat = erase (1 + List.length params) original in
    let arity = retain_section_parameters params original flat ind.mind_entry_arity in
    let ind = { ind with mind_entry_lc=[flat]; mind_entry_arity=arity } in
    let mie = { decl.entry.mie with mind_entry_inds=[ind] } in
    (* Projection flags are in source order, locations and implicits in context order. *)
    Global.push_context_set decl.entry.global_univs;
    let kn = DeclareInd.declare_mutual_inductive_with_eliminations mie decl.entry.ubinders
      [decl.entry.param_impls,[]] ~indlocs:decl.indlocs ~default_dep_elim:[info.default_dep_elim] in
    let ind = kn,0 in
    let projections = Internal.declare_projections ind ~kind:decl.projections_kind
      ~inhabitant_id:info.inhabitant_id (keep (List.rev fields) data.proj_flags)
      ~fieldlocs:(keep fields info.fieldlocs) (keep fields info.implfs) in
    if data.is_coercion = AddCoercion then
      ComCoercion.try_add_new_coercion (GlobRef.ConstructRef (ind,1)) ~local:false ~reversible:false;
    Internal.declare_structure_entry (Structures.Structure.make (Global.env ()) ind projections);
    if List.exists (fun f -> Option.has_some f.Data.pf_coercion) data.proj_flags then
      declare_parents ind decl.entry info fields data.proj_flags projections
  | _ -> CErrors.user_err (Pp.str "Prod Inductive does not support mutual structures.")
