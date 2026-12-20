(* Expand only registered, fully applied structure coercions.  Reconstruct
   the parent as a defined record projection: Rocq puts it in scope for
   subsequent fields without adding a constructor argument. *)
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

(* Detype the checked telescope, not the original notation. Keep parameter
   placeholders distinct from both the receiving context and inner binders. *)
let expand avoid (r,u,args) name t attr =
  let env = Global.env () in
  let mib,mip = Inductive.lookup_mind_specif env r.name in
  let sigma,instance,_,_ = Derive_inductive_predicates.source_universes env mib.mind_universes in
  let ctx = Vars.subst_instance_context instance (fst mip.mind_nf_lc.(0)) in
  let fields = List.filter (fun p -> p.proj_true) r.projections in
  let ids = List.map projection_id fields in
  let avoid = List.fold_right Id.Set.add ids avoid in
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
  let externalize impargs ty =
    let fresh = Namegen.Generator.fresh, Nameops.Fresh.of_set avoid in
    let term = Detyping.detype Detyping.Later ~avoid:fresh env sigma (EConstr.of_constr ty) in
    let vars,univs = Constrextern.extern_env env sigma in
    let vars = Id.Set.union vars avoid in
    replace subst (Constrextern.extern_glob_type ~impargs (vars,univs) term) in
  let externalize kinds ty =
    Flags.without_option Constrextern.print_universes
      (Flags.with_option Flags.raw_print (externalize kinds)) ty in
  let rec open_fields subst ps = function
    | [] -> []
    | Context.Rel.Declaration.LocalDef (_,b,_) :: rest ->
      open_fields (Vars.substl subst b :: subst) ps rest
    | Context.Rel.Declaration.LocalAssum (_,ty) :: rest ->
      let p = List.hd ps in
      let id = projection_id p in
      let gr = match p.proj_body with
        | Some c -> GlobRef.ConstRef c
        | None -> CErrors.user_err Pp.(str "Missing parent projection " ++ Id.print id ++ str ".") in
      let kinds = Impargs.select_stronger_impargs (Impargs.implicits_of_global gr)
        |> CList.skipn_at_best (r.nparams + 1) |> List.map Impargs.binding_kind_of_status in
      let ty = externalize kinds (Vars.substl subst ty) in
      let flags = { rfu_attrs=[]; rfu_instance=NoInstance; rfu_priority=None; rfu_notation=[];
        rfu_coercion=(if Coercionops.coercion_exists gr then AddCoercion else NoCoercion) } in
      (AssumExpr (CAst.make (Name id),[],ty),flags) ::
        open_fields (Constr.mkVar id :: subst) (List.tl ps) rest in
  let ctx = CList.skipn r.nparams (List.rev ctx) in
  let flat = open_fields (List.rev_map (fun (id,_) -> Constr.mkVar id) params) fields ctx in
  let ctor = Libnames.qualid_of_path (Nametab.path_of_global (GlobRef.ConstructRef (r.name,1))) in
  let body = CAst.make (CAppExpl ((ctor,u),args @ List.map explicit ids)) in
  flat @ [DefExpr (name,[],body,Some t),attr]

let flatten (((decl,((bs,more) as params),sort,body),nots) as original) =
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
    let field (d,a) =
      (match d with
       | DefExpr (n,_,_,_) -> CErrors.user_err ?loc:n.loc
           Pp.(str "Prod Inductive expects stored fields, not local definitions.")
       | AssumExpr _ -> ());
      let opts,attrs = List.partition (fun x -> fst x.CAst.v = "unflatten") a.rfu_attrs in
      let a = {a with rfu_attrs=attrs} in
      let found = match d,a.rfu_coercion with
        | AssumExpr (n,[],t),AddCoercion -> Option.map (fun p -> p,n,t) (parent !seen t)
        | _ -> None in
      let result = match opts,found with
        | [],Some (p,n,t) -> expand !seen p n t a
        | [],None | [{CAst.v=(_,Attributes.VernacFlagEmpty);_}],Some _ -> [d,a]
        | _ -> CErrors.user_err ?loc:(field_name d).loc
           Pp.(str "#[unflatten] requires a registered, fully applied structure coercion.") in
      List.iter (fun (d,_) -> seen := add !seen (field_name d)) result;
      result in
    (decl,params,sort,RecordDecl (ctor,List.concat_map field fields,record)),nots
