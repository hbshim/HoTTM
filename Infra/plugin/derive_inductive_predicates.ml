(* Generate predicate, admissibility and completion families from the fields of a Rocq inductive structure. *)
open Names
open Declarations

type mode = Predicate | Completion | Admissibility

let error msg = CErrors.user_err Pp.(str "Derive Predicates: " ++ msg)

(* Start each family with the inductive's ordered, rigid universe binders and
   constraints. A nested Sigma can need additional levels for algebraic sorts. *)
let source_universes env = function
  | Monomorphic ->
    Evd.from_env env, UVars.Instance.empty, UState.default_univ_decl, false
  | Polymorphic ctx ->
    let names = UVars.AbstractContext.names ctx in
    let quality sigma name = Evd.new_quality_variable ?name:(Nameops.Name.to_option name) sigma in
    let level sigma name =
      Evd.new_univ_level_variable ?name:(Nameops.Name.to_option name) Evd.univ_rigid sigma in
    let sigma, qs = CArray.fold_left_map quality (Evd.from_env env) names.quals in
    let sigma, us = CArray.fold_left_map level sigma names.univs in
    let instance = UVars.Instance.of_array (Array.map (fun q -> Sorts.Quality.QVar q) qs, us) in
    let sigma = Evd.add_constraints sigma (UVars.AbstractContext.instantiate instance ctx) in
    let decl = { UState.default_univ_decl with
      univdecl_qualities = Array.to_list qs; univdecl_instance = Array.to_list us } in
    sigma, instance, decl, true

let rec mentions_inductive env ind t = match Constr.kind t with
  | Constr.Ind (other, _) -> Environ.QInd.equal env other ind
  | _ -> Constr.fold (fun found sub -> found || mentions_inductive env ind sub) false t

let check_shape env ind mib mip =
  if mib.mind_ntypes <> 1 then error (Pp.str "mutual inductives are unsupported.");
  if mib.mind_finite = CoFinite then error (Pp.str "coinductives are unsupported.");
  if Array.length mip.mind_consnames <> 1 then error (Pp.str "expected exactly one constructor.");
  if mip.mind_nrealdecls <> 0 then error (Pp.str "indexed inductives are unsupported.");
  if mip.mind_consnrealdecls.(0) = 0 then error (Pp.str "the constructor has no fields.");
  if Option.has_some mib.mind_template then error (Pp.str "template-polymorphic inductives are unsupported.");
  if Inductive.is_private (mib, mip) || Option.has_some mip.mind_squashed then
    error (Pp.str "the inductive has restricted elimination.");
  let telescope, _ = mip.mind_nf_lc.(0) in
  if List.exists (fun d -> mentions_inductive env ind (Context.Rel.Declaration.get_type d)) telescope
  then error (Pp.str "recursive constructor fields are unsupported.")

type binder = {
  label : Name.t;
  var : Id.t Constr.binder_annot;
  ty : Constr.types;
  uses : Id.Set.t;
}

let id b = b.var.binder_name
let lambda b = Term.mkNamedLambda b.var b.ty

(* Open the checked telescope with fresh variables, so that moving an
   independent field cannot capture a section variable or a nested binder. *)
let open_telescope env context =
  let open Context.Rel.Declaration in
  let open_binder (avoid, subst) = function
    (* Defined parent projections contribute dependencies, never slots. *)
    | LocalDef (_,value,_) -> (avoid, Vars.substl subst value :: subst), None
    | LocalAssum (na, ty) ->
      let name = Namegen.next_name_away na.binder_name avoid in
      let ty = Vars.substl subst ty in
      let b = { label = na.binder_name; var = Context.map_annot (fun _ -> name) na;
                ty; uses = Environ.global_vars_set env ty } in
      (Id.Set.add name avoid, Constr.mkVar name :: subst), Some b
  in
  let avoid = Environ.ids_of_named_context_val (Environ.named_context_val env) in
  List.filter_map Fun.id (snd (List.fold_left_map open_binder (avoid, []) (List.rev context)))

(* Dependencies point strictly left. One right-to-left pass also includes
   variables used only in the types of the retained arguments. *)
let closure binders needed =
  List.fold_right (fun b needed ->
    if Id.Set.mem (id b) needed then Id.Set.union b.uses needed else needed) binders needed

let fresh_type env sigma path =
  let ref = Nametab.locate (Libnames.qualid_of_string ("HoTTM.Foundation.BasicTypes." ^ path)) in
  let sigma, t = Evd.fresh_global env sigma ref in
  sigma, EConstr.to_constr sigma t

let rec pack env sigma = function
  | [] ->
    let sigma, unit = fresh_type env sigma "One.One" in
    Typing.check env sigma (EConstr.of_constr unit) EConstr.mkSet, unit
  | [b] -> sigma, b.ty
  | b :: rest ->
    let sigma, tail = pack env sigma rest in
    let sigma, sum = fresh_type env sigma "Sig.Sig" in
    sigma, Constr.mkApp (sum, [|b.ty; lambda b tail|])

let family env sigma mode params fields target =
  let deps = closure fields target.uses in
  let fixed, missing = List.partition (fun b ->
    Id.equal (id b) (id target) || Id.Set.mem (id b) deps) fields in
  let sigma, args, result = match mode, missing with
    | Admissibility, _ | Predicate, [] ->
      sigma, List.filter (fun b -> Id.Set.mem (id b) deps) fixed, target.ty
    | Completion, _ | Predicate, _ ->
      let sigma, result = pack env sigma missing in
      sigma, fixed, result
  in
  let body = List.fold_right lambda args result in
  let needed = closure params (Environ.global_vars_set env body) in
  let params = List.filter (fun b -> Id.Set.mem (id b) needed) params in
  sigma, params, EConstr.of_constr (List.fold_right lambda params body)

(* Rocq normally prepends each section variable's own implicit status at End.
   Reapply the explicit Arguments declaration to the discharged signature.
   Only Rocq's ordinary argument metadata is exported to clients. *)
let explicit_arguments = Libobject.(declare_object (local_object
  "HOTTM-PREDICATE-ARGUMENTS"
  ~cache:(fun gr -> Impargs.set_implicits (Lib.sections_are_opened ()) gr [[]])
  ~discharge:Option.make))

let declare env sigma ~udecl ~poly ~arguments name body =
  let sigma, typ = Typing.type_of env sigma body in
  let sigma = Evd.minimize_universes ~collapse_sort_variables:false sigma in
  let body = EConstr.to_constr sigma body in
  let typ = EConstr.to_constr sigma typ in
  let args, sort = Reduction.dest_arity env typ in
  let typ = if Sorts.is_prop sort then Term.it_mkProd_or_LetIn Constr.mkSet args else typ in
  let univs = Evd.check_univ_decl ~poly sigma udecl in
  let entry = Declare.definition_entry ~types:typ ~univs body in
  let c = Declare.declare_constant ~name ~kind:Decls.(IsDefinition Definition)
    (Declare.DefinitionEntry entry) in
  let gr = GlobRef.ConstRef c in
  (match arguments with
   | None -> Lib.add_leaf (explicit_arguments gr)
   | Some kinds -> Impargs.set_implicits false gr [kinds]);
  Declare.definition_message name;
  c

let derive ?structure ?(origins=Id.Map.empty) mode reference =
  let ind = match Nametab.locate reference with
    | GlobRef.IndRef ind -> ind
    | _ | exception Not_found -> error Pp.(str "expected an inductive, got " ++ Libnames.pr_qualid reference ++ str ".")
  in
  let env = Global.env () in
  let mib, mip = Inductive.lookup_mind_specif env ind in
  check_shape env ind mib mip;
  let sigma, instance, udecl, poly = source_universes env mib.mind_universes in
  let context = Vars.subst_instance_context instance (fst mip.mind_nf_lc.(0)) in
  if (structure <> Some Structure_literal.Prod && not (Structure_literal.is_prod ind)
      && List.exists Context.Rel.Declaration.is_local_def context)
     || List.exists Context.Rel.Declaration.is_local_def mib.mind_params_ctxt
  then error (Pp.str "let-bound parameters and fields are unsupported.");
  let sorts = Retyping.sorts_of_context env sigma (EConstr.of_rel_context context) in
  List.iter (fun sort -> match EConstr.ESorts.kind sigma sort with
    | Sorts.SProp | Sorts.QSort _ ->
      error (Pp.str "fields must have a declared type in Prop, Set, or Type.")
    | Sorts.Prop | Sorts.Set | Sorts.Type _ -> ())
    (CList.firstn mip.mind_consnrealdecls.(0) sorts);
  let params, fields = CList.chop mib.mind_nparams (open_telescope env context) in
  let inherited =
    if Option.has_some structure || Structure_literal.is_prod ind then
      let kinds = Impargs.select_stronger_impargs (Impargs.implicits_of_global (GlobRef.IndRef ind)) in
      Some (List.mapi (fun i p ->
        let status = Stdlib.Option.join (List.nth_opt kinds i) in
        id p, (Name.Anonymous, Impargs.binding_kind_of_status status)) params)
    else None in
  let suffix = match mode with
    | Predicate -> "_pred" | Completion -> "_completion" | Admissibility -> "_admissible" in
  let terminal = id (CList.last fields) in
  let check_name seen field = match field.label with
    | Anonymous -> error (Pp.str "every constructor field must be named.")
    | Name label ->
      let terminal_pred = Option.has_some structure && Id.equal (id field) terminal in
      let name = if terminal_pred then Id.of_string "pred" else Nameops.add_suffix label suffix in
      if Id.Set.mem name seen then error Pp.(str "duplicate generated name " ++ Id.print name ++ str ".");
      Declare.check_exists name;
      Id.Set.add name seen, (name, field)
  in
  let _, outputs = List.fold_left_map check_name Id.Set.empty fields in
  let predicates = List.fold_left (fun acc (name, field) ->
    let sigma, retained, body = family env sigma mode params fields field in
    let arguments = Option.map (fun kinds -> List.map (fun p -> List.assoc (id p) kinds) retained) inherited in
    let c = declare env sigma ~udecl ~poly ~arguments name body in
    Id.Map.add (Nameops.Name.get_id field.label) c acc) Id.Map.empty outputs in
  Option.iter (fun origin ->
    if not (Structure_literal.is_owner ind) then Structure_query.register ind origins predicates;
    Structure_literal.register origin ind) structure
