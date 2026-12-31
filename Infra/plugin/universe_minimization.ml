(* Universe choices on already elaborated, transparent terms. All trials are
   local values. In particular, do not allocate fresh universes, mutate the
   evar map, register a trial declaration, or catch an interrupt. *)
open Names
open Univ
module L = Level
module U = UVars.UContext
module I = UVars.Instance

let enabled = Goptions.declare_bool_option_and_ref
    ~key:["HoTTM";"Minimize";"Universes"] ~value:Universe_default.enabled ()
let diagnostics = Goptions.declare_bool_option_and_ref
    ~key:["HoTTM";"Universe";"Diagnostics"] ~value:false ()
let budget = Goptions.declare_nat_option_and_ref
    ~key:["HoTTM";"Universe";"Trials"] ~value:128 ()

let report name message =
  if diagnostics.get () then
    Feedback.msg_notice Pp.(str "HoTTM universes " ++ Id.print name ++ str " " ++ str (message ()))

exception Retain of string
let require ok why = if not ok then raise (Retain why)

let no_effects sigma =
  let eff = Evd.eval_side_effects sigma in
  Safe_typing.is_empty_private_constants eff.seff_private && Cmap.is_empty eff.seff_roles

let context sigma decl typ body =
  let used = Vars.universes_of_constr ~init:(Vars.universes_of_constr typ) body in
  let state = UState.restrict (Evd.ustate sigma) used in
  match fst (UState.check_univ_decl ~poly:true state decl) with
  | UState.Polymorphic_entry uc -> uc
  | _ -> raise (Retain "unsupported monomorphic context")

(* First occurrence, type before body, left-to-right kernel traversal and
   instance slot order. Never sort candidates by the internal level number.
   A multiple maximum has no distinguished first operand. *)
let ordered_levels local typ body =
  let seen = ref L.Set.empty and order = ref [] in
  let visit l =
    if L.Set.mem l local && not (L.Set.mem l !seen) then begin
      seen := L.Set.add l !seen;
      order := l :: !order
    end in
  let visitor = Vars.{
    visit_sort = (fun () s ->
      let ls = L.Set.inter local (Sorts.levels s) in
      require (L.Set.cardinal ls <= 1) "unsupported universe maximum";
      L.Set.iter visit ls);
    visit_instance = (fun () u -> Array.iter visit (snd (I.to_array u)));
    visit_relevance = (fun () _ -> ()) } in
  let rec walk t =
    Vars.visit_kind_univs visitor () (Constr.kind t);
    Constr.iter walk t in
  walk typ; walk body;
  List.rev !order

let check_term env typ body =
  ignore (Typeops.infer_type env typ);
  let j = Typeops.infer env body in
  require (Conversion.conv_leq env j.uj_type typ = Ok ()) "failed cumulative typing"

type contract = Strict | Reviewed

(* Specializing an argument of an operation's type can change unification
   far downstream, even after open conversion succeeds. For the automatic
   path only consider auxiliary slots of transparent constant applications.
   Inductive instances and levels used directly in sorts are intentional. *)
let protect_arguments env protected body =
  let protect l = protected := L.Set.add l !protected in
  let inspect c u =
    let d = Environ.lookup_constant c env in
    let slots = snd (I.to_array u) in
    if Array.length slots > 0 then match d.Declarations.const_body with
      | Declarations.Def _ ->
        L.Set.iter (fun l -> match L.var_index l with
          | Some i -> protect slots.(i)
          | None -> ()) (Vars.universes_of_constr d.const_type)
      | _ -> Array.iter protect slots in
  let visitor = Vars.{
    visit_sort = (fun () s -> L.Set.iter protect (Sorts.levels s));
    visit_instance = (fun () u -> Array.iter protect (snd (I.to_array u)));
    visit_relevance = (fun () _ -> ()) } in
  let rec walk t =
    (match Constr.kind t with
     | Constr.Const (c,u) -> inspect c u
     | k -> Vars.visit_kind_univs visitor () k);
    Constr.iter walk t in
  walk body

(* A repeatable admission test for routine conversion. Charge each term
   occurrence and traverse each reachable transparent constant once. This
   bounds inspection, not reduction. Kernel conversion must still finish. *)
let small_dependencies env typ body =
  let left = ref 4096 and seen = ref Cset.empty in
  let rec walk t =
    decr left;
    require (!left >= 0) "outside automatic dependency budget";
    (match Constr.kind t with
     | Constr.Const (c,_) when not (Cset.mem c !seen) ->
       seen := Cset.add c !seen;
       let d = Environ.lookup_constant c env in
       walk d.const_type;
       (match d.const_body with Declarations.Def value -> walk value | _ -> ())
     | _ -> ());
    Constr.iter walk t in
  walk typ; walk body

let minimize ~name ~contract ~limit env sigma decl typ body =
  let uc = context sigma decl typ body in
  let q,n = U.size uc in
  require (q = 0) "unsupported sort qualities";
  require (contract = Reviewed || n <= 64) "outside automatic width (64)";
  let levels = snd (I.to_array (U.instance uc)) in
  let local = Array.fold_right L.Set.add levels L.Set.empty in
  let protected = ref (Vars.universes_of_constr typ) in
  Array.iteri (fun i a -> if a <> Name.Anonymous then
    protected := L.Set.add levels.(i) !protected) (U.names uc).univs;
  if contract = Strict then begin
    require (Constraints.is_empty (U.constraints uc)) "constrained context";
    small_dependencies env typ body;
    protect_arguments env protected body
  end;
  require (not (L.Set.subset local !protected)) "nothing to remove";
  let order = ordered_levels local typ body in
  let pinned,free = List.partition (fun l -> L.Set.mem l !protected) order in
  let indices = List.mapi (fun i l -> l,i) order |>
    List.fold_left (fun m (l,i) -> L.Map.add l i m) L.Map.empty in
  let label l = if L.is_set l then "0" else "v" ^ string_of_int (L.Map.find l indices) in
  let old = Environ.push_context uc env in
  let graph = Environ.universes old in
  require (not (UGraph.type_in_type graph)) "unsupported unchecked universes";
  let bounds = U.constraints uc in
  let add l edge m = L.Map.update l (fun es -> Some (edge :: Option.default [] es)) m in
  let edges = Constraints.fold (fun (a,_,b as e) m -> add a e (add b e m)) bounds L.Map.empty in
  let subst = ref L.Map.empty and kept = ref pinned and steps = ref 0 in
  let image l = subst_univs_level_level !subst l in
  let choose l =
    let incident = Option.default [] (L.Map.find_opt l edges) in
    let try_level k =
      require (!steps < limit) "trial budget exhausted";
      incr steps;
      let apply v = if L.equal v l then k else image v in
      if List.for_all (fun (a,r,b) -> UGraph.check_constraint graph (apply a,r,apply b)) incident
      then (subst := L.Map.add l k !subst; true)
      else false in
    if not (try_level L.set || List.exists try_level !kept) then kept := l :: !kept in
  report name (fun () -> Printf.sprintf "input=%d bounds=%d protected=[%s] limit=%d" n
    (Constraints.cardinal bounds) (String.concat "," (List.map label pinned)) limit);
  List.iter choose free;
  require (not (L.Map.is_empty !subst)) "no admissible reduction";
  let replace = Vars.subst_univs_level_constr (Sorts.QVar.Map.empty,!subst) in
  let after = replace body in
  let compact = context sigma decl typ after in
  report name (fun () ->
    let changes = List.filter_map (fun l -> Option.map (fun k -> label l ^ "->" ^ label k)
      (L.Map.find_opt l !subst)) free in
    Printf.sprintf "proposed=%d bounds=%d trials=%d [%s]" (snd (U.size compact))
      (Constraints.cardinal (U.constraints compact)) !steps (String.concat "," changes));
  require (snd (U.size compact) < n) "no smaller context";
  require (Constr.equal typ (replace typ)) "type changed";
  let expected = Array.to_list levels |> List.filter (fun l -> not (L.Map.mem l !subst)) in
  require (List.equal L.equal expected (Array.to_list (snd (I.to_array (U.instance compact)))))
    "retained positions changed";
  (* Both inclusions, using the very restriction Declare will compute.
     Project every old model, and extend every new model by the substitution. *)
  let reduced = Environ.push_context compact env in
  require (UGraph.check_constraints (U.constraints compact) graph) "new restriction";
  let substituted = subst_univs_level_constraints !subst bounds in
  require (UGraph.check_constraints substituted (Environ.universes reduced)) "no extension";
  check_term old typ body;
  check_term reduced typ after;
  if contract = Strict then begin
    require (Conversion.conv old body after = Ok ()) "failed open conversion";
    (* Keep even redundant published edges. A positional consumer can
       observe their disappearance via inference at its next application. *)
    require (Constraints.equal bounds (U.constraints compact)) "changed constraint vector"
  end;
  report name (fun () -> "validated");
  after,compact

let automatic name env sigma decl types body =
  try
    require (no_effects sigma) "unsupported private effects";
    let sigma' = Evd.minimize_universes sigma in
    let term e = match EConstr.to_constr_opt sigma' e with
      | Some t -> t | None -> raise (Retain "unresolved evars") in
    let after,_ = minimize ~name ~contract:Strict ~limit:(budget.get ())
        env sigma' decl (term types) (term body) in
    EConstr.of_constr after
  with
  | Retain why -> report name (fun () -> "unchanged: " ^ why); body
  | Type_errors.TypeError _ | UGraph.UniverseInconsistency _ ->
    report name (fun () -> "unchanged: validation rejected by kernel"); body
