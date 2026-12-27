(* Read computation clauses in the environment in which a library was compiled.
   Unification specializes constructor indices. Only the kernel checks a proposed
   equation, after every remaining argument has become a rigid local variable. *)
open Names
module E = EConstr
exception No_clause

let global gr = Libnames.string_of_path (Nametab.path_of_global gr)
let basename name = List.hd (List.rev (String.split_on_char '.' name))
let head_ref sigma t =
  let h, _ = E.decompose_app sigma t in
  match E.kind sigma h with
  | Constr.Const (c, _) -> Some (GlobRef.ConstRef c)
  | Constr.Ind (i, _) -> Some (GlobRef.IndRef i)
  | Constr.Construct (c, _) -> Some (GlobRef.ConstructRef c)
  | _ -> None

let arg_kinds gr =
  Impargs.(select_stronger_impargs (implicits_of_global gr))
  |> List.map (fun s -> match Impargs.binding_kind_of_status s with
    | Glob_term.Explicit -> "explicit" | MaxImplicit -> "brace" | NonMaxImplicit -> "bracket")

(* Apply a telescope to fresh placeholders. The argument names printed by Rocq
   can be overridden by a subsequent Arguments command. *)
let spine ?(open_families=false) env sigma typ =
  let rec loop sigma acc t = match E.kind sigma t with
    | Constr.Prod (na, ty, rest) ->
      let sigma, x = Evarutil.new_evar ~typeclass_candidate:false env sigma ty in
      let k, _ = E.destEvar sigma x in
      loop sigma ((k, na.Context.binder_name, x) :: acc) (E.Vars.subst1 x rest)
    | Constr.LetIn (_, v, _, rest) -> loop sigma acc (E.Vars.subst1 v rest)
    | Constr.Cast (v, _, _) -> loop sigma acc v
    | _ when open_families ->
      let view = Reductionops.whd_all env sigma t in
      (match E.kind sigma view with Constr.Prod _ -> loop sigma acc view
       | _ -> sigma, List.rev acc, t)
    | _ -> sigma, List.rev acc, t in
  loop sigma [] typ

let rigidify ?(original=Evar.Map.empty) env sigma binders =
  let current = ref env in
  let variables = Hashtbl.create 17 in
  let used = ref (Environ.ids_of_named_context_val (Environ.named_context_val env)) in
  let rec rigid t = match E.kind sigma t with
    | Constr.Evar (k, _) ->
      (match Hashtbl.find_opt variables k with Some x -> x | None ->
       let name, typ = match Evar.Map.find_opt k original with
         | Some (Some binder) -> binder
         | _ ->
           let _, name, _ = try List.find (fun (v,_,_) -> Evar.equal v k) binders
             with Not_found -> raise No_clause in
           name, Evd.evar_concl (Evd.find_undefined sigma k) in
       let typ = rigid typ in
       ignore (Typeops.infer_type !current (E.to_constr sigma typ));
       let hint = match name with Name.Name id -> id | Anonymous ->
         let short = Stdlib.Option.map (fun gr -> basename (global gr)) (head_ref sigma typ) in
         Id.of_string (match short with Some "Nat" -> "n" | _ -> "x") in
       let id = Namegen.next_ident_away hint !used in
       used := Id.Set.add id !used;
       let annot = Context.make_annot id (Retyping.relevance_of_type !current sigma typ) in
       current := E.push_named (Context.Named.Declaration.LocalAssum (annot, typ)) !current;
       let x = E.mkVar id in Hashtbl.add variables k x; x)
    | _ -> E.map sigma rigid t in
  current, rigid

let convertible ?expected env sigma lhs rhs =
  let l = E.to_constr sigma lhs and r = E.to_constr sigma rhs in
  (* Infer both sides independently. Conversion never instantiates a variable or
     uses a mathematical equality lemma, including a lemma whose body is opaque. *)
  let lt = Environ.j_type (Typeops.infer env l) and rt = Environ.j_type (Typeops.infer env r) in
  let well_typed = match expected with
    | None -> Conversion.conv_leq env rt lt = Ok ()
    | Some ty ->
      let ty = E.to_constr sigma ty in
      Conversion.conv_leq env lt ty = Ok () && Conversion.conv_leq env rt ty = Ok () in
  well_typed && Conversion.conv env l r = Ok ()

let local_names env =
  Environ.named_context env |> List.map (fun d -> Id.to_string (Context.Named.Declaration.get_id d))
  |> String.concat " "

let app f args = E.mkApp (f, Array.of_list args)
let terms entries = List.map (fun (_,_,x) -> x) entries
let arguments print env sigma gr lhs =
  let _, args = E.decompose_app sigma lhs in
  let kinds = arg_kinds gr in
  let previous = ref None in
  List.concat (List.mapi (fun i a ->
    let mode = Stdlib.Option.value ~default:"explicit" (List.nth_opt kinds i) in
    let ty = Retyping.get_type_of env sigma a in
    let group = match !previous with
      | Some (m,t) when m = mode && E.eq_constr sigma t ty -> mode ^ "+"
      | _ -> mode in
    previous := Some (mode,ty); [group;print a]) (Array.to_list args))

(* Stop when Rocq's lazy evaluator reaches the argument scrutinized by an
   elimination. Constructed records may contain large proofs in their fields. *)
let scrutinized env sigma t =
  let infos = Evarutil.create_clos_infos env sigma RedFlags.all in
  let head, stack = CClosure.whd_stack infos (CClosure.create_tab ())
    (CClosure.inject (E.to_constr ~abort_on_undefined_evars:false sigma t)) CClosure.empty_stack in
  let elimination = function
    | CClosure.ZcaseT _ | CClosure.Zproj _ | CClosure.Zfix _ -> true
    | _ -> false in
  match CClosure.fterm_of head with
  | CClosure.FEvar (key,_,_,_) when List.exists elimination stack -> key
  | _ -> raise No_clause

let short_expression sigma t =
  let count = ref 0 in
  let rec visit x =
    incr count;
    if !count > 180 then raise No_clause;
    match E.kind sigma x with
    | Constr.Case _ | Constr.Fix _ | Constr.CoFix _ | Constr.Evar _ -> raise No_clause
    | _ -> E.iter sigma visit x in
  visit t

let is_eliminator gr =
  let name = basename (global gr) in
  List.exists (fun suffix -> name = suffix || String.ends_with ~suffix:("_" ^ suffix) name)
    ["rect";"rec";"ind";"sind"]

let branch_rows ~emit ~printer env sigma gr name binders result_type f =
  let lhs = app f (terms binders) in
  let key = scrutinized env sigma lhs in
  let _,_,scrut = List.find (fun (v,_,_) -> Evar.equal v key) binders in
  let ty = Retyping.get_type_of env sigma scrut in
  let ((mi,j as ind), u), params = Inductiveops.find_inductive env sigma ty in
  let mind = Environ.lookup_mind mi env in
  (* A private representation does not supply the public generators of a HIT. *)
  if mind.Declarations.mind_private <> None then raise No_clause;
  let family = global (GlobRef.IndRef ind) in
  (* A proof by numerical induction does not give a computation clause for
     arithmetic. A projection hidden inside a composite does not make its
     enclosing operation an eliminator for that record. *)
  let equality = "HoTTM.Foundation.Equality.eq" in
  if family <> equality &&
     Stdlib.Option.fold ~none:false ~some:(fun h -> global h = equality) (head_ref sigma result_type)
     && not (is_eliminator gr) then raise No_clause;
  (match gr with
   | GlobRef.ConstRef c when mind.mind_record <> Declarations.NotRecord &&
                               not (Structures.Structure.is_projection c || is_eliminator gr) ->
     let body = Reductionops.whd_betaiotazeta env sigma (Reductionops.whd_const c env sigma lhs) in
     let h,_ = E.decompose_app sigma body in
     (match E.kind sigma h with Constr.Case _ | Constr.Proj _ | Constr.Fix _ -> ()
      | _ -> (match head_ref sigma h with Some h when is_eliminator h -> () | _ -> raise No_clause))
   | _ -> ());
  let pack = mind.mind_packets.(j) in
  let params = CList.firstn mind.mind_nparams params in
  Array.iteri (fun idx _ ->
    try
      let ctor = app (E.mkConstructU ((ind,idx+1),u)) params in
      let s, fields, result = spine env sigma (Retyping.get_type_of env sigma ctor) in
      let s = Evarconv.unify env s Conversion.CONV ty result in
      let s = Evarconv.unify env s Conversion.CONV scrut (app ctor (terms fields)) in
      (* Unification proposes the constructor indices. Kernel checking uses the
         original declaration's universe and sort context, including for every
         rigid local. Constraints added by unification are not assumptions. *)
      let (qualities,levels),_ = Evd.sort_context_set s in
      let fresh = Univ.Level.Set.diff levels (Univ.ContextSet.levels (Evd.universe_context_set sigma)) in
      let env = Environ.push_qualities qualities (Environ.push_context_set (Univ.ContextSet.of_set fresh) env) in
      (* A template constructor may introduce a fresh placeholder for a parameter.
         Keep its declared type. If several endpoints coincide, the constructor
         supplies the common type of their single remaining local. *)
      let original = List.fold_left (fun map (v,name,x) -> match E.kind s x with
        | Constr.Evar (key,_) ->
          let binder = if Evar.Map.mem key map then None
            else Some (name, Evd.evar_concl (Evd.find_undefined sigma v)) in
          Evar.Map.add key binder map
        | _ -> map) Evar.Map.empty binders in
      let scope, rigid = rigidify ~original env s (binders @ fields) in
      let left = app f (List.map rigid (terms binders)) in
      let env = !scope in
      (* A refolded recursive call can carry a different universe instance.
         Discard an ill-typed presentation and try ordinary head reduction. *)
      let check right =
        short_expression s right;
        if E.eq_constr s left right || head_ref s right = Some gr then raise No_clause;
        if not (convertible env s left right) then raise No_clause;
        right in
      let right =
        try check (Tacred.whd_simpl env s left)
        with No_clause | Type_errors.TypeError _ ->
          check (Reductionops.whd_all env s left) in
      begin
        let print = printer env s in
        emit (["computation";name;"";"judgmental";print left;print right;
               family; local_names env] @ arguments print env s gr left)
      end
    with No_clause | Type_errors.TypeError _ | Evarconv.UnableToUnify _
       | Pretype_errors.PretypeError (_,_,CannotUnify _) -> ()) pack.mind_consnames

let law_patterns = List.map Str.regexp
  [".*_beta\\(_.*\\|$\\)"; ".*_comp\\(t?[01]\\|utes?\\|$\\)$";
   ".*_refl$"; ".*_at_reflexivity$"; ".*_judgmental$";
   "^ua_counit$"; ".*substitution_realization$"; "^conjugation_agrees$"]

let computation_law name =
  let n = basename name in
  let fiber_cases = String.starts_with ~prefix:"HoTTM.Tests.Integration.FoundationalInterfaces." name &&
    List.mem n ["open_lift";"reflexive_base";"concat_in_fiber";"associativity_in_fiber";
                "inverse_in_fiber";"path_in_fiber";"const_in_fiber";"const_inverse_in_fiber"] in
  fiber_cases ||
  List.exists (fun re -> Str.string_match re n 0) law_patterns

let rec references sigma t =
  let head,args = E.decompose_app sigma t in
  let nested = List.concat_map (references sigma) (Array.to_list args) in
  match head_ref sigma head with None -> nested | Some gr -> gr :: nested

let law_row ~emit ~printer env sigma name binders t =
  let scope, rigid = rigidify env sigma binders in
  let t = rigid t in
  let env = !scope in
  let h,args = E.decompose_app sigma (Reductionops.whd_all env sigma t) in
  match head_ref sigma h,args with
  | Some eq, [|ty;lhs;rhs|] when global eq = "HoTTM.Foundation.Equality.eq" ->
    let lhs = Reductionops.whd_beta env sigma lhs and rhs = Reductionops.whd_beta env sigma rhs in
    let print = printer env sigma in
    let short = basename name in
    let prefix = try String.sub short 0 (Str.search_forward (Str.regexp "_beta") short 0)
      with Not_found -> "" in
    let wanted = match short with
      | "FreeEqualityGroupoid_compt0" | "FreeEqualityGroupoid_compt1" -> "FreeEqualityGroupoid_rect"
      | "FreeEqualityGroupoid_comp0" | "FreeEqualityGroupoid_comp1" -> "FreeEqualityGroupoid_rec"
      | "FreeEqualityGroupoidRel_compt0" | "FreeEqualityGroupoidRel_compt1" -> "FreeEqualityGroupoidRel_rect"
      | "FreeEqualityGroupoidRel_comp0" | "FreeEqualityGroupoidRel_comp1" -> "FreeEqualityGroupoidRel_rec"
      | "ua_counit" -> "ua"
      | "projection_refl" -> "realize"
      | "substitution_realization" -> "eq_dom_rect"
      | "inverse_substitution_realization" -> "eq_cod_rect"
      | "conjugation_agrees" -> "conjugate"
      | _ -> prefix in
    let refs = if wanted = "" then [] else references sigma lhs in
    let owner = match List.find_opt (fun gr -> basename (global gr) = wanted) refs with
      | Some gr -> Some gr
      | None when short = "conjugation_agrees" -> head_ref sigma rhs
      | None ->
        (match head_ref sigma lhs with
         | Some h when List.mem (global h) ["HoTTM.Foundation.Equality.ap";"HoTTM.Foundation.DependentEquality.apd"] ->
           let _, args = E.decompose_app sigma lhs in
           (match if Array.length args > 2 then head_ref sigma args.(2) else None with
            | Some operation when is_eliminator operation -> Some operation | _ -> Some h)
         | Some (GlobRef.ConstRef c as h) when Structures.Structure.is_projection c ->
           let _, args = E.decompose_app sigma lhs in
           let n = Structures.Structure.projection_nparams c in
           (match if Array.length args > n then head_ref sigma args.(n) else None with
            | Some (GlobRef.ConstRef _ as operation) -> Some operation | _ -> Some h)
         | other -> other) in
    (match owner with None -> () | Some gr ->
      let direct = head_ref sigma lhs = Some gr in
      let judgmental = convertible ~expected:ty env sigma lhs rhs in
      let family = if direct && (String.ends_with ~suffix:"_rect" (global gr) || basename (global gr) = "rect")
        then let _, args = E.decompose_app sigma lhs in
          if Array.length args = 0 then "" else
          let typ = Retyping.get_type_of env sigma args.(Array.length args - 1) in
          Stdlib.Option.fold ~none:"" ~some:global (head_ref sigma typ)
        else "" in
      if not judgmental then begin
        (* A parameter used only by the proof is a genuine premise of the
           displayed law. For example, structural transfer needs its identity law. *)
        let used = Environ.ids_of_named_context_val (Environ.named_context_val env) in
        let missing = List.filter_map (fun (_,_,x) ->
          let x = rigid x in
          if Id.Set.mem (E.destVar sigma x) used then None else Some x) binders in
        if missing <> [] then begin
          let show = printer !scope sigma in
          emit ("hypotheses" :: name :: List.map (fun x ->
            show x ^ " : " ^ show (Retyping.get_type_of !scope sigma x)) missing)
        end
      end;
      emit (["computation";global gr;name;(if judgmental then "judgmental" else "propositional");
             print lhs;print rhs;family;local_names !scope] @ (if direct then arguments print env sigma gr lhs else [])))
  | _ -> ()

let inspect ~emit ~printer ~statement env name gr =
  match gr with
  | GlobRef.ConstRef c when Environ.mem_constant c env && Environ.named_context env = [] ->
    let law = computation_law name in
    let transparent = match (Environ.lookup_constant c env).Declarations.const_body with
      | Declarations.Def _ -> true | _ -> false in
    if law || (transparent && not statement) then begin
      let sigma,f = E.fresh_global ~rigid:Evd.univ_rigid env (Evd.from_env env) gr in
      let (qualities,_),_ = Evd.sort_context_set sigma in
      let env = Environ.push_qualities qualities (Environ.set_universes (Evd.universes sigma) env) in
      let ty = Arguments_renaming.rename_type (Retyping.get_type_of env sigma f |> E.to_constr sigma) gr in
      let sigma,binders,t = spine ~open_families:law env sigma (E.of_constr ty) in
      if law then law_row ~emit ~printer env sigma name binders t;
      if transparent && not statement && not law then
        try branch_rows ~emit ~printer env sigma gr name binders t f
        with No_clause | Not_found -> ()
    end
  | _ -> ()
