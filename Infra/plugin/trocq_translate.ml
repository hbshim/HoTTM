(* Relational elaboration in an explicit context of triples. Trial branches
   use persistent evar maps. Only a unique successful derivation is committed. *)
open Names
open Ltac2_plugin
open Hottm_ua.Trocq_class
open Hottm_ua.Trocq_rules
module Registry = Trocq_registry
module E = EConstr

type triple = {left:E.t; right:E.t; evidence:E.t}
type scope = {
  explicit : relation option;
  stationary : bool;
  variables : triple list;
  labels : GlobRef.t list;
  flexible : (E.t * (strength * strength)) list;
}

let same env sigma x y =
  match Reductionops.infer_conv ~pb:Conversion.CONV env sigma x y with
  | Some sigma -> sigma
  | None -> CErrors.user_err Pp.(str "Incompatible transfer endpoints " ++
      Printer.pr_econstr_env env sigma x ++ str " and " ++ Printer.pr_econstr_env env sigma y)

let variable env sigma typ name =
  let id = Namegen.next_ident_away (Id.of_string name)
    (Environ.ids_of_named_context_val (Environ.named_context_val env)) in
  let ann = Context.make_annot id (Retyping.relevance_of_type env sigma typ) in
  let decl = Context.Named.Declaration.LocalAssum (ann,typ) in
  E.push_named decl env, E.mkVar id, decl

let contains env sigma t endpoint =
  Hottm_ua.Trocq_path.rank env sigma t endpoint > 0

let stationary env sigma ctx t =
  ctx.stationary &&
  not (List.exists (fun x -> contains env sigma t x.left) ctx.variables) &&
  Option.cata (fun r -> not (contains env sigma t r.source)) true ctx.explicit

let selected env ctx label = match label with
  | None -> true
  | Some g -> List.exists (Environ.QGlobRef.equal env g) ctx.labels

let candidates ?target env sigma ctx required term =
  let head,args = Registry.endpoint env sigma term in
  let rules = List.filter_map (function
    | Registry.Rule (label,ref) when selected env ctx label ->
      let sigma,w = Evd.fresh_global env sigma ref in
      let arity,output,src,_ = Registry.describe env sigma w in
      if not (E.eq_constr_nounivs sigma src head) then None
      else if Array.length args=arity then Some (label,ref,sigma,w,output,args)
      else if arity=0 && Option.is_empty required = Option.is_empty output then
        (* A fixed endpoint can itself be an application. Its arguments
           are already in the witness. Discard mismatches before selecting
           a label or suppressing a derived lift. *)
        let _,left,right = Registry.conclusion env sigma (Retyping.get_type_of env sigma w) in
        let convert = Reductionops.infer_conv ~pb:Conversion.CONV env in
        Option.bind (convert sigma left term) (fun sigma ->
          let trial = Option.cata (convert sigma right) (Some sigma) target in
          Option.map (fun sigma -> label,ref,sigma,w,output,[||]) trial)
      else None
    | _ -> None) !Registry.entries in
  (* Explicit labels are ordered. Preserve ambiguity within a label or
     among defaults, but respect the first matching explicit choice. *)
  let matches label (l,_,_,_,_,_) =
    Option.cata (Environ.QGlobRef.equal env label) false l in
  match List.find_opt (fun l -> List.exists (matches l) rules) ctx.labels with
  | Some l -> List.filter (matches l) rules
  | None when rules<>[] -> rules
  | None -> List.filter_map (function
    | Registry.Lift (h,c,ref) when Some c=required && E.isRefX env sigma h head ->
      let sigma,w = Evd.fresh_global env sigma ref in
      let arity,_,_,_ = Registry.describe env sigma w in
      if Array.length args=arity then Some (None,ref,sigma,w,Some c,args) else None
    | _ -> None) !Registry.entries

exception Demand of E.t * (strength * strength)

let demand sigma ctx term required =
  List.iter (fun (key,current) ->
    if E.eq_constr sigma key term then
      let next = combine current required in
      if next <> current then raise (Demand (key,next))) ctx.flexible

let rec family sigma ty = match E.kind sigma ty with
  | Sort _ -> true
  | Prod (_,_,b) -> family sigma b
  | _ -> false

let sort env sigma (m,n) (p,q) ty =
  let strong_output = strong m || strong n in
  let sigma,value = if strong_output then
      let sigma,fn = fresh env sigma ("Trocq.Param_Type." ^ param (m,n) ^ "_Type44") in
      let code,section = Registry.proofs false in
      let sigma,encoder = Evd.fresh_global env sigma code in
      if m=Coherent || n=Coherent then
        let sigma,law = Evd.fresh_global env sigma section in
        checked env sigma fn [encoder;law]
      else checked env sigma fn [encoder]
    else
      (* A weak universe rule can carry an arbitrary relation between
         elements. Do not demand an equivalence from each pair of types. *)
      let sigma,left = fresh env sigma (hierarchy ("map" ^ string p)) in
      let sigma,right = fresh env sigma (hierarchy ("map" ^ string q)) in
      apply env sigma ("Trocq.Param.P" ^ param (m,n) ^ "_Type") [left;right] in
  let r = inspect env sigma value in same env sigma r.source ty,r

(* In the type of a displayed rule the third binder prescribes the evidence
   needed for its first two arguments. Bound terms retain their exact witness. *)
let rec translate ?target ?(elements=(Zero,Zero)) env sigma ctx required term =
  let term = Reductionops.whd_betalet env sigma term in
  let as_relation w =
    let r = inspect env sigma w in
    let sigma = same env sigma r.source term in
    weaken env sigma r required in
  match ctx.explicit with
  | Some r when Hottm_ua.Trocq_path.rank env sigma term r.source=2 -> as_relation r.witness
  | _ ->
    match List.find_opt (fun v -> E.eq_constr sigma v.left term) ctx.variables with
    | Some v ->
      demand sigma ctx term required;
      as_relation v.evidence
    | None ->
      let rules = candidates ?target env sigma ctx (Some required) term in
      if rules<>[] then begin
        let sigma,t = registered ?target env sigma ctx (Some required) term rules in
        sigma,inspect env sigma t.evidence
      end else
      match E.kind sigma term with
      | App (head,args) when List.exists (fun v -> E.eq_constr sigma head v.left) ctx.variables ->
        demand sigma ctx head required;
        let sigma,v = applied_variable env sigma ctx head args in
        let r = inspect env sigma v.evidence in
        let sigma = same env sigma r.source term in
        weaken env sigma r required
      | Sort _ -> sort env sigma required elements term
      | _ when stationary env sigma ctx term ->
        let sigma,w = apply env sigma (hierarchy ("id_" ^ param required)) [term] in
        sigma,inspect env sigma w
      | Prod (na,a,b) -> product ?target env sigma ctx required elements na a b
      | App (f,[|x|]) when ctx.stationary && E.isRef sigma f ->
        (* At a fixed index type the relation is equality. Congruence of a
           fixed family is enough. A changing index type has no such rule. *)
        let v = match List.find_opt (fun v -> E.eq_constr sigma x v.left) ctx.variables with
          | Some v -> v | None -> reject "Supply a displayed relation for the changing index." in
        let a = Retyping.get_type_of env sigma x in
        let sigma,p = apply env sigma "HoTTM.Foundation.Equality.ap"
          [a;Retyping.get_type_of env sigma term;f;x;v.right;v.evidence] in
        let target = E.mkApp (f,[|v.right|]) in
        let sigma,w = apply env sigma "Trocq.TypeWitness.eq_relation" [term;target;p] in
        weaken env sigma (inspect env sigma w) required
      | _ -> CErrors.user_err Pp.(str ("No " ^ param required ^ " transfer rule for ") ++
          Printer.pr_econstr_env env sigma term)

and product ?target env sigma ctx ((m,n) as required) result_elements na a body =
  let dependent = not (E.Vars.noccurn sigma 1 body) in
  (* A requested target can select a rule inside the product. Substitute
     the target variable into its motive, never the source variable. Keep
     the final conversion check even when a target is still an evar. *)
  let dom,cod = match target with
    | None -> None,None
    | Some t ->
      match E.kind sigma (Reductionops.whd_all env sigma t) with
      | Prod (_,a,b) -> Some a,Some b
      | _ -> None,None in
  let ((u,v) as input_class) = domain dependent required in
  let flexible = dependent && family sigma a && not (strong u || strong v) &&
    not (Option.cata (fun r -> E.eq_constr sigma r.source a) false ctx.explicit) in
  (* For a weak universe relation start with 00. A use of the bound
     type can require a stronger relation on its elements. Replay only
     this product with the join, using its original evar map. The finite
     class order bounds the number of strictly increasing retries. *)
  let rec solve elements =
    let sigma,input = translate ?target:dom ~elements env sigma ctx input_class a in
    let finish sigma b b' fiber =
      let proofs = if strong m || strong n then Some (Registry.proofs true) else None in
      let sigma,w = function_rule ?proofs env sigma ~dependent required input b b' fiber in
      sigma,inspect env sigma w in
    if not dependent then
      let b = E.Vars.lift (-1) body in
      let target = Option.bind cod (fun t ->
        if E.Vars.noccurn sigma 1 t then Some (E.Vars.lift (-1) t) else None) in
      let sigma,r = translate ?target ~elements:result_elements env sigma ctx required b in
      finish sigma b r.target r.witness
    else
      let sigma,rel = apply env sigma (hierarchy (param input.strength ^ ".R")) (arguments input) in
      let local,x,dx = variable env sigma a "src" in
      let local,y,dy = variable local sigma input.target "dst" in
      let sigma,ty = checked local sigma rel [x;y] in
      let local,r,dr = variable local sigma ty "related" in
      let variables = {left=x; right=y; evidence=r} :: ctx.variables in
      let target = Option.map (E.Vars.subst1 y) cod in
      let demands = if flexible then (x,elements)::ctx.flexible else ctx.flexible in
      let inner = {ctx with variables;flexible=demands} in
      match translate ?target ~elements:result_elements local sigma inner required (E.Vars.subst1 x body) with
      | sigma,output ->
        let abstract = E.mkNamedLambda_or_LetIn sigma in
        let fiber = abstract dx (abstract dy (abstract dr output.witness)) in
        finish sigma (E.mkLambda (na,a,body)) (abstract dy output.target) fiber
      | exception Demand (key,next) when flexible && E.eq_constr sigma key x ->
        solve next in
  solve (Zero,Zero)

and element ?expected env sigma ctx term =
  let term = Reductionops.whd_betalet env sigma term in
  match List.find_opt (fun v -> E.eq_constr sigma v.left term) ctx.variables with
  | Some v -> sigma,v
  | None ->
    match E.kind sigma term,expected with
    | Lambda (_,a,body),Some relation ->
      (* Read the displayed relation from the consuming rule. In particular
         it need not be the graph of a function or even a ParamMN record.
         The result function abstracts only the target argument, whereas
         its compatibility proof abstracts the entire triple. *)
      let introduce env sigma ty name =
        let _,dom,cod = E.destProd sigma (Reductionops.whd_all env sigma ty) in
        let local,x,dx = variable env sigma dom name in
        local,x,dx,dom,E.Vars.subst1 x cod in
      let local,x,dx,dom,rest = introduce env sigma relation "src" in
      let sigma = same env sigma a dom in
      let local,y,dy,_,rest = introduce local sigma rest "dst" in
      let local,r,dr,_,expected = introduce local sigma rest "related" in
      let variables = {left=x;right=y;evidence=r} :: ctx.variables in
      let sigma,v = element ~expected local sigma {ctx with variables} (E.Vars.subst1 x body) in
      let abstract = E.mkNamedLambda_or_LetIn sigma in
      let right = abstract dy v.right in
      let evidence = abstract dx (abstract dy (abstract dr v.evidence)) in
      let sigma,_ = Typing.type_of env sigma right in
      let sigma,_ = Typing.type_of env sigma evidence in
      sigma,{left=term;right;evidence}
    | _ ->
    let head,args = E.decompose_app sigma term in
    if List.exists (fun v -> E.eq_constr sigma head v.left) ctx.variables then
      applied_variable env sigma ctx head args
    else registered env sigma ctx None term (candidates env sigma ctx None term)

and applied_variable env sigma ctx head args =
  let fn = List.find (fun v -> E.eq_constr sigma head v.left) ctx.variables in
  let step (sigma,fn) arg =
    let sigma,x = element env sigma ctx arg in
    let sigma,right = checked env sigma fn.right [x.right] in
    let sigma,evidence = checked env sigma fn.evidence [arg;x.right;x.evidence] in
    sigma,{left=E.mkApp (fn.left,[|arg|]);right;evidence} in
  Array.fold_left step (sigma,fn) args

and registered ?target env sigma ctx required term rules =
  let argument (sigma,fn) arg =
    let ty = Retyping.get_type_of env sigma fn in
    let bs,_ = E.decompose_prod_n sigma 3 ty in
    let _,expected = List.hd bs in
    let needed = match Registry.classification env sigma expected with
      | Some c -> Some c
      | None ->
        (* The second index in a dependent telescope can itself be a type.
           Its class is carried by the already selected universe witness. *)
        let local = List.fold_left (fun e (na,t) ->
          E.push_rel (Context.Rel.Declaration.LocalAssum (na,t)) e) env (List.rev (List.tl bs)) in
        Registry.classification local sigma (Reductionops.whd_all local sigma expected) in
    let sigma,v = match needed with
      | Some c ->
        let sigma,r = translate env sigma ctx c arg in
        sigma,{left=arg;right=r.target;evidence=r.witness}
      | None ->
        match E.kind sigma (Reductionops.whd_betalet env sigma arg) with
        | Lambda _ ->
          let _,target = List.nth bs 1 in
          let local,dummy,_ = variable env sigma (E.Vars.subst1 arg target) "target_function" in
          let expected = E.Vars.substl [dummy;arg] expected in
          let sigma,v = element ~expected local sigma ctx arg in
          (* Only the relation was inspected under the placeholder. The
             application below is checked in the original context. *)
          sigma,v
        | _ -> element env sigma ctx arg in
    (* A freshly built function witness should use the requested fiber
       level when possible. Typing alone only imposes a cumulative upper
       bound and leaves an unrelated fresh level in the public term. Keep
       cumulativity for an already fixed, strictly smaller witness. *)
    let sigma = match needed, E.kind sigma arg with
      | Some _, (Prod _ | Sort _) ->
        let required = E.Vars.substl [v.right;arg] expected in
        let actual = Retyping.get_type_of env sigma v.evidence in
        Option.default sigma (Reductionops.infer_conv ~pb:Conversion.CONV env sigma actual required)
      | _ -> sigma in
    checked env sigma fn [arg;v.right;v.evidence] in
  let attempt (_,ref,sigma,w,output,args) =
    if Option.is_empty required <> Option.is_empty output then
      reject "Expected a different kind of transfer witness.";
    begin match output,required with
    | Some (m,n),Some (p,q) -> ignore (route m p); ignore (route n q)
    | _ -> ()
    end;
    let sigma,w = Array.fold_left argument (sigma,w) args in
    let _,left,right = Registry.conclusion env sigma (Retyping.get_type_of env sigma w) in
    let sigma = same env sigma left term in
    let sigma = Option.cata (fun t -> same env sigma right t) sigma target in
    let sigma,w = match required with
      | None -> sigma,w
      | Some c -> let sigma,r = weaken env sigma (inspect env sigma w) c in sigma,r.witness in
    ref,sigma,{left=term;right;evidence=w} in
  let errors = ref [] in
  let successes = List.filter_map (fun rule ->
    try Some (attempt rule) with
    | Demand _ as e -> raise e
    | e when CErrors.noncritical e ->
      errors := e :: !errors; None) rules in
  match successes with
  | [_,sigma,v] -> sigma,v
  | [] -> begin match !errors with
    | [e] -> raise e
    | _ -> CErrors.user_err Pp.(str "No applicable transfer witness for " ++ Printer.pr_econstr_env env sigma term)
    end
  | xs -> CErrors.user_err Pp.(str "Ambiguous transfer. Select one of " ++
      prlist_with_sep pr_comma (fun (r,_,_) -> Printer.pr_global r) xs)

let action env sigma forward explicit labels source target =
  let explicit = Option.map (inspect env sigma) explicit in
  Option.iter (fun r ->
    if not (contains env sigma source r.source) then reject "The subject does not contain the source endpoint.") explicit;
  let labels = List.map (fun id -> Nametab.locate (Libnames.qualid_of_ident id)) labels in
  let ctx = {explicit;stationary=(forward && Option.has_some explicit);variables=[];labels;flexible=[]} in
  let direction = if forward then One,Zero else Zero,One in
  let sigma,r = translate ?target env sigma ctx direction source in
  let sigma = Option.cata (fun t -> same env sigma t r.target) sigma target in
  apply env sigma (hierarchy (if forward then "map" else "comap")) (arguments r)

let () =
  let open Tac2externals in
  let open Tac2ffi in
  define { Tac2expr.mltac_plugin = "HoTTM.transfer"; mltac_tactic = "action" }
    (bool @-> option constr @-> list ident @-> constr @-> option constr @-> tac constr)
    (fun forward explicit labels source target ->
      run (fun env sigma -> action env sigma forward explicit labels source target))

(* The opt-in coercion hook is called only after Rocq's own coercions.
   Do not commit speculative evars on failure or supply sort coercions. *)
let hook_name = "HoTTM.transfer"
let coercion env sigma ~flags:_ value ~inferred ~expected =
  match expected with
  | Coercion.Sort | Coercion.Product -> None
  | Coercion.Type target ->
    try
      let sigma,f = action env sigma true None [] inferred (Some target) in
      let sigma,term = checked env sigma f [value] in
      let sigma = Typing.check env sigma term target in
      Some (sigma,term,target)
    with e when CErrors.noncritical e -> None

let () = Coercion.register_hook ~name:hook_name coercion
let set_coercion enabled =
  if enabled then Coercion.activate_hook ~name:hook_name
  else Coercion.deactivate_hook ~name:hook_name

(* Preview uses exactly the same derivation as refinement, but does not
   commit its evar map. Show the action itself so that users can inspect
   named witnesses and any intermediate forgetful projections. *)
let preview labels target =
  Proofview.Goal.enter_one (fun goal ->
    let env = Proofview.Goal.env goal and sigma = Proofview.Goal.sigma goal in
    try
      let trial,fn = action env sigma false None labels (Proofview.Goal.concl goal) target in
      let ty = Retyping.get_type_of env trial fn in
      let _,next,_ = E.destProd trial (Reductionops.whd_all env trial ty) in
      Feedback.msg_notice Pp.(str "Goal transfer (Param01)" ++ fnl () ++
        str "New goal  " ++ Printer.pr_econstr_env env trial next ++ fnl () ++
        str "Action  " ++ Printer.pr_econstr_env env trial fn);
      Proofview.tclUNIT ()
    with e when CErrors.noncritical e ->
      let e,info = Exninfo.capture e in Proofview.tclZERO ~info e)

let () =
  let open Tac2externals in
  let open Tac2ffi in
  define { Tac2expr.mltac_plugin = "HoTTM.transfer"; mltac_tactic = "preview" }
    (list ident @-> option constr @-> tac unit) preview
