(* The branch record has the very same parameters and fields as the
   checked constructor. Recursive fields refer to the original family.
   In particular, no induction hypothesis is ever a projection. *)
open Names
open Declarations
open Derive_inductive_predicates

let name = Id.of_string
let data_name = name "Data"
let var b = Constr.mkVar (id b)
let apply f xs = Term.applist (f,xs)

let statuses ind count =
  let ks = Impargs.select_stronger_impargs (Impargs.implicits_of_global (GlobRef.IndRef ind)) in
  List.init count (fun i ->
    Name.Anonymous, Impargs.binding_kind_of_status (Stdlib.Option.join (List.nth_opt ks i)))

(* Preserve the checked, pre-erasure context for reconstruction on Data.
   The parent computations do not become constructor slots or hypotheses. *)
type plan = {
  original : Constr.rel_context;
  syntax : Constrexpr.constr_expr;
  flags : Record.Data.projection_flags list;
  origins : Structure_inheritance.field_origin list Id.Map.t;
  params_ctx : Constr.rel_context;
  universes : UState.named_universes_entry;
}

let declare_joint ~atts ~companions kind ds groups =
  let open Vernacexpr in
  let open Constrexpr in
  let open Entries in
  let (head,params,sort,cs),notes = match ds with
    | [((head,params,sort,Constructors cs),notes)] -> (head,params,sort,cs),notes
    | _ -> error (Pp.str "joint fields require a single inductive declaration.") in
  let specs = ref Id.Map.empty in
  let expand ((attr,(c,result)) as original) =
    match List.assoc_opt c.CAst.v groups with
    | None -> original
    | Some fs ->
      let origins = ref Id.Map.empty in
      let companion = ref None in
      let _,(_,u) = head in
      let record = Structure_inheritance.flatten companion (ref Id.Set.empty) origins
        (((NoCoercion,(CAst.make data_name,u)),params,None,RecordDecl (None,fs,None)),[]) in
      Option.iter (fun fixed -> companions := Id.Map.add c.v fixed !companions) !companion;
      let flags,fs = match Vernacentries.preprocess_inductive_decl ~atts:[] kind [record] with
        | Record {records=[r];_} ->
          List.map (fun (_,f,_) -> f) r.cfs, r.cfs
        | _ -> assert false in
      let binder (d,_,notes) =
        if notes <> [] then error (Pp.str "place notation on the family, outside the alternative.");
        match d with
        | AssumExpr (n,bs,t) ->
          CLocalAssum ([n],None,Default Glob_term.Explicit,Constrexpr_ops.mkProdCN bs t)
        | DefExpr (n,[],v,t) -> CLocalDef (n,None,v,t)
        | DefExpr _ -> error (Pp.str "expected a stored field.") in
      let syntax = Constrexpr_ops.mkProdCN (List.map binder fs) result in
      specs := Id.Map.add c.v (flags,!origins,syntax) !specs;
      attr,(c,syntax) in
  let ds = [((head,params,sort,Constructors (List.map expand cs)),notes)] in
  let decl,typing_flags = match Vernacentries.preprocess_inductive_decl ~atts kind ds with
    | Inductive {flags;udecl;typing_flags;private_ind;uniform;inductives} ->
      ComInductive.interp_mutual_inductive ~env:(Global.env ()) ~flags ?typing_flags
        udecl inductives ~private_ind ~uniform,typing_flags
    | _ -> assert false in
  let ind = List.hd decl.mie.mind_entry_inds in
  let plans = ref Id.Map.empty in
  let rec erase t = match Constr.kind t with
    | Constr.Prod (n,ty,b) -> Constr.mkProd (n,ty,erase b)
    | Constr.LetIn (_,v,_,b) -> erase (Vars.subst1 v b)
    | _ -> t in
  let flatten c t = match Id.Map.find_opt c !specs with
    | None -> t
    | Some (flags,origins,syntax) ->
      let original,_ = Term.decompose_prod_decls t in
      if List.length original <> List.length flags then
        error (Pp.str "unexpected let or product in the result of a joint alternative.");
      plans := Id.Map.add c {original;syntax;flags;origins;params_ctx=decl.mie.mind_entry_params;
                             universes=decl.univ_binders} !plans;
      erase t in
  let lc = List.map2 flatten ind.mind_entry_consnames ind.mind_entry_lc in
  let mie = {decl.mie with mind_entry_inds=[{ind with mind_entry_lc=lc}]} in
  Global.push_context_set decl.uctx;
  ignore (DeclareInd.declare_mutual_inductive_with_eliminations ~default_dep_elim:decl.default_dep_elim
    ?typing_flags ~indlocs:decl.indlocs mie decl.univ_binders decl.implicits);
  List.iter (Metasyntax.add_notation_interpretation ~local:false (Global.env ())) decl.where_notations;
  List.iter (fun q -> ComCoercion.try_add_new_coercion (Nametab.locate q)
    ~local:false ~reversible:true) decl.coercions;
  !plans

(* The kernel telescope determines the slots and their types. Only the
   surface binders retain the insertion mode of a function field's own
   arguments. Match by stored name, skipping reconstructed parents. *)
let projection_implicits syntax nparams fields =
  let open Constrexpr in
  let rec binders f t = match t.CAst.v with
    (* HoTTM's dependent product is still a recursive notation here.
       Other notations need not introduce binders. *)
    | CNotation (_,(_, "∏ _ .. _ , _"), ([body],[],[],[bs]))
    | CProdN (bs,body) ->
      List.concat_map (function
        | CLocalAssum (ns,_,Default k,ty) -> List.map (fun n -> f n k ty) ns
        | _ -> []) bs @ binders f body
    | CDelimiters (_,_,body)
    | CLetIn (_,_,_,body) -> binders f body
    | _ -> [] in
  let manual n k _ =
    CAst.make ?loc:n.CAst.loc (match k with
      | Glob_term.Explicit -> None
      | Glob_term.MaxImplicit -> Some (n.v,true)
      | Glob_term.NonMaxImplicit -> Some (n.v,false)) in
  let slots = binders (fun n _ ty -> n.CAst.v,binders manual ty) syntax in
  let prefix = List.init (nparams+1) (fun _ -> CAst.make None) in
  List.map (fun d ->
    match List.assoc_opt (Context.Rel.Declaration.get_name d) slots with
    | Some (_::_ as impls) -> prefix @ impls
    | _ -> []) fields

let data_record plan syntax mib mip k sigma instance udecl poly context =
  let open Entries in
  let fields,params = CList.chop mip.mind_consnrealdecls.(k) context in
  if List.exists Context.Rel.Declaration.is_local_def fields then
    error (Pp.str "use named arguments, not let-bound constructor fields.");
  let n = List.length fields in
  let head = Constr.mkRel (n + List.length params + 1) in
  let ty = apply head (Context.Rel.instance_list Constr.mkRel n params) in
  let sort = UVars.subst_instance_sort instance mip.mind_sort in
  let entry = {
    mind_entry_typename=data_name; mind_entry_arity=Constr.mkSort sort;
    mind_entry_consnames=[name "build"];
    mind_entry_lc=[Term.it_mkProd_or_LetIn ty fields] } in
  let univs = Evd.check_univ_decl ~poly sigma udecl in
  let universes = match fst univs with
    | UState.Polymorphic_entry ctx -> Polymorphic_ind_entry ctx
    | UState.Monomorphic_entry _ -> Monomorphic_ind_entry in
  let mie = {
    mind_entry_record=(if n=0 then None else Some None);
    mind_entry_finite=Finite; mind_entry_params=params; mind_entry_inds=[entry];
    mind_entry_universes=universes; mind_entry_private=None;
    mind_entry_variance=Option.map (Array.map (fun _ -> None)) mib.mind_variance } in
  let data = DeclareInd.declare_mutual_inductive_with_eliminations mie univs [[],[]],0 in
  let flags = Record.Data.{pf_coercion=None; pf_instance=None; pf_canonical=true} in
  let flags = match plan with
    | None -> List.init n (fun _ -> flags)
    | Some p -> List.filter_map (fun (d,flag) ->
        if Context.Rel.Declaration.is_local_def d then None else Some flag)
        (List.combine (List.rev p.original) p.flags) in
  let syntax = match plan with None -> syntax | Some p -> p.syntax in
  let projections = if n=0 then [] else
    Record.Internal.declare_projections data ~kind:Decls.Definition
      ~inhabitant_id:(name "data") flags (projection_implicits syntax mib.mind_nparams fields) in
  if n<>0 then Record.Internal.declare_structure_entry (Structures.Structure.make (Global.env ()) data projections);
  data,projections

(* The target of a dependent telescope is a single point of its total
   space. A path there compares the later coordinates after transport.
   Keep each checked result argument, including repetitions and constants. *)
let indexed ctor mip sigma instance udecl poly params fields actual kinds =
  let env = Global.env () in
  let args = List.map var params in
  let arity = Vars.subst_instance_context instance mip.mind_arity_ctxt in
  let indices = CList.skipn (List.length params) (fst (telescope env arity)) in
  let avoid = List.fold_left (fun s b -> Id.Set.add (id b) s)
    (Environ.ids_of_named_context_val (Environ.named_context_val env)) (params @ fields @ indices) in
  let fresh base = Namegen.next_ident_away (name base) avoid in
  let target = fresh "target" and input = fresh "entry" and point = fresh "index" in
  let bind x ty = Term.mkNamedLambda (Context.make_annot x Sorts.Relevant) ty in
  let global path =
    try Nametab.locate (Libnames.qualid_of_string ("HoTTM.Foundation." ^ path))
    with Not_found -> error Pp.(str "indexed completion requires HoTTM.Foundation.Equality (missing " ++
      str path ++ str ").") in
  let state = ref sigma in
  let fresh_ref path =
    let s,t = Evd.fresh_global env !state (global path) in
    state := s; EConstr.to_constr s t in
  let sigma_type b body =
    apply (fresh_ref "BasicTypes.Sig.Sig") [b.ty;lambda b body] in
  let rec total = function
    | [] -> assert false
    | [b] -> b.ty
    | b::bs -> sigma_type b (total bs) in
  (* Share the exact instance of each Sigma with its constructor and
     projections. Instantiate the tail at the preceding coordinate. *)
  let split ty =
    let head,args = Constr.decompose_app_list ty in
    let u = snd (Constr.destInd head) in
    let op label xs = apply (Constr.mkRef (global ("BasicTypes.Sig." ^ label),u)) (args @ xs) in
    let next x = Vars.subst1 x (let _,_,body = Constr.destLambda (List.nth args 1) in body) in
    op,next in
  let rec tuple ty = function
    | [] -> assert false
    | [v] -> v
    | v::vs -> let op,next = split ty in op "pair" [v;tuple (next v) vs] in
  let rec project n ty value =
    if n=0 then [],value else
    let op,next = split ty in
    let a = op "pr1" [value] in
    let rest,last = project (n-1) (next a) (op "pr2" [value]) in
    a::rest,last in
  let space = total indices in
  let source = tuple space actual in
  let dest = Constr.mkVar target in
  let eq = fresh_ref "Equality.eq" in
  let condition = apply eq [space;source;dest] in
  let completion missing = List.fold_right sigma_type missing condition in
  let define ~family label body =
    let body = List.fold_right lambda params (bind target space body) in
    ignore (declare ~family (Global.env ()) !state ~udecl ~poly ~arguments:(Some kinds)
      label (EConstr.of_constr body)) in
  let common = !state in
  let all = completion fields in
  let packed = !state in
  define ~family:true (name "at_index") all;
  List.iter (fun b ->
    state := common;
    let deps = Id.Set.add (id b) (closure fields b.uses) in
    let fixed,missing = List.partition (fun f -> Id.Set.mem (id f) deps) fields in
    define ~family:true (Nameops.add_suffix (Nameops.Name.get_id b.label) "_completion_at")
      (List.fold_right lambda fixed (completion missing))) fields;
  state := packed;
  let xs,p = project (List.length fields) all (Constr.mkVar input) in
  let before,last = project (List.length indices-1) space (Constr.mkVar point) in
  let motive = bind point space (apply (Constr.mkIndU (fst ctor,instance)) (args @ before @ [last])) in
  let start = Vars.replace_vars (List.map2 (fun b x -> id b,x) fields xs) source in
  let value = apply (Constr.mkConstructU (ctor,instance)) (args @ xs) in
  let transport = Constr.mkRef (global "Equality.transport",snd (Constr.destInd eq)) in
  define ~family:false (name "pack")
    (bind input all (apply transport [space;motive;start;dest;p;value]))

let declare_branch ?plan ?(ordinary=false) ?(defer=false) ~syntax ~register ((ind,j) as ctor) =
  let mib,mip = Global.lookup_inductive ind in
  let sigma,instance,udecl,poly,context,{params;fields;indices;_} = analyze ~branch:ordinary ~prod:true ctor in
  let data,projections = data_record plan syntax mib mip (j-1) sigma instance udecl poly context in
  let kinds = statuses ind mib.mind_nparams in
  Impargs.set_implicits false (GlobRef.IndRef data) [kinds];
  Option.iter (fun p ->
    Structure_inheritance.reconstruct ~owner:ind data p.universes p.params_ctx (name "data")
      p.original p.flags (List.map (fun _ -> None) p.original) projections) plan;
  register data;
  let ctor_args = Impargs.select_stronger_impargs (Impargs.implicits_of_global (GlobRef.ConstructRef ctor)) in
  let modes = List.map (fun s -> Name.Anonymous,Impargs.binding_kind_of_status s) ctor_args in
  Impargs.set_implicits false (GlobRef.ConstructRef (data,1)) [modes];
  let q = Libnames.qualid_of_ident data_name in
  if fields <> [] then begin
    let origins = match plan with None -> Id.Map.empty | Some p -> p.origins in
    derive ~origins ~structure:Structure_literal.Prod Predicate q;
    derive Completion q;
    derive Admissibility q
  end;
  Structure_literal.register_branch data ctor;
  let args = List.map var params in
  let x = Namegen.next_ident_away (name "d") (List.fold_left (fun s p -> Id.Set.add (id p) s)
      (Environ.ids_of_named_context_val (Environ.named_context_val (Global.env ()))) params) in
  let d = Constr.mkVar x in
  let typ = apply (Constr.mkIndU (data,instance)) args in
  let project p = match p.Structures.Structure.proj_body with
    | Some c -> apply (Constr.mkConstU (c,instance)) (args @ [d])
    | None -> error Pp.(str "cannot project " ++ Name.print p.proj_name) in
  let body = apply (Constr.mkConstructU (ctor,instance)) (args @ List.map project projections) in
  let def label body arguments =
    ignore (declare ~family:false (Global.env ()) sigma ~udecl ~poly ~arguments:(Some arguments)
      (name label) (EConstr.of_constr (List.fold_right lambda params body))) in
  if fields = [] then def "literal" body kinds;
  def "inject" (Term.mkNamedLambda (Context.make_annot x Sorts.Relevant) typ body)
    (List.map (fun _ -> Name.Anonymous,Glob_term.MaxImplicit) params);
  if not defer && mip.mind_nrealargs > 0 then
    indexed ctor mip sigma instance udecl poly params fields indices kinds
