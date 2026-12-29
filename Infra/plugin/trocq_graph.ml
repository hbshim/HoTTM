(* Explicit graph generation is separate from the default transfer database.
   A graph belongs to its map by kernel identity, never by a printed suffix. *)
open Names
open Ltac2_plugin

let entries = Summary.ref ~name:"hottm-transfer-graphs" Cmap.empty
let cache (f, r) =
  let previous = Option.default Cset.empty (Cmap.find_opt f !entries) in
  entries := Cmap.add f (Cset.add r previous) !entries
let subst (s, (f, r)) = Mod_subst.subst_constant s f, Mod_subst.subst_constant s r
let exported = Libobject.declare_object (Libobject.global_object "HoTTM transfer graph"
  ~cache ~subst:(Some subst) ~discharge:Option.make)
let local = Libobject.declare_object (Libobject.local_object_nodischarge
  "HoTTM local transfer graph" ~cache)

let constant = function
  | GlobRef.ConstRef c -> c
  | _ -> CErrors.user_err (Pp.str "A transfer graph requires a named map.")
let graph_name name = Nameops.add_suffix name "_graph"

(* [after] counts elaborated binders, including implicit parameters. Inspect
   the residual product in its own context before constructing Fun.toParam. *)
let generate ~after ~scope ~name reference =
  Declare.check_exists name;
  let f = constant reference in
  let env = Global.env () in
  let sigma, value = Evd.fresh_global env (Evd.from_env env) reference in
  let rec prefix env context n ty =
    match EConstr.kind sigma (Reductionops.whd_all env sigma ty) with
    | Prod (_, a, b) when n = 0 ->
      if not (EConstr.Vars.noccurn sigma 1 b) then
        CErrors.user_err (Pp.str "Dependent result at the selected arrow. Fix its index with 'after' or supply a displayed relation.");
      context, a, EConstr.Vars.lift (-1) b
    | Prod (na, a, b) ->
      let d = Context.Rel.Declaration.LocalAssum (na, a) in
      prefix (EConstr.push_rel d env) (d::context) (n-1) b
    | _ -> CErrors.user_err (Pp.str "Expected a function after the fixed parameter prefix.") in
  let context, a, b = prefix env [] after (Retyping.get_type_of env sigma value) in
  let args = Context.Rel.instance EConstr.mkRel 0 context in
  let value = if after = 0 then value else EConstr.mkApp (value, args) in
  let sigma, graph = Evd.fresh_global env sigma
    (Nametab.locate (Libnames.qualid_of_string "Trocq.Common.Fun.toParam")) in
  let body = EConstr.it_mkLambda_or_LetIn (EConstr.mkApp (graph, [|a; b; value|])) context in
  let sigma, ty = Typing.type_of env sigma body in
  let info = Declare.Info.make ~poly:(Environ.is_polymorphic env reference) ~scope () in
  let cinfo = Declare.CInfo.make ~name ~typ:(Some ty) () in
  let r = Declare.declare_definition ~info ~cinfo ~opaque:false ~body sigma in
  let entry = match scope with
    | Locality.Global Locality.ImportDefaultBehavior -> exported
    | _ -> local in
  Lib.add_leaf (entry (f, constant r))

let lookup c =
  let graphs = Option.default Cset.empty (Cmap.find_opt c !entries) in
  match Cset.elements graphs with
  | [r] -> Ok r
  | [] -> Error Pp.(str "No visible transfer graph for " ++ Constant.print c)
  | rs -> Error Pp.(str "Ambiguous transfer graph. Supply a witness explicitly: " ++
                    prlist_with_sep pr_comma Constant.print rs)

let show reference =
  match lookup (constant reference) with
  | Error msg -> CErrors.user_err msg
  | Ok r -> Feedback.msg_notice (Constant.print r)

let resolve term =
  Proofview.Goal.enter_one (fun goal ->
    let env = Proofview.Goal.env goal and sigma = Proofview.Goal.sigma goal in
    let head, args = EConstr.decompose_app sigma term in
    match EConstr.kind sigma head with
    | Const (f, _) ->
      begin match lookup f with
      | Error msg -> Tacticals.tclFAIL msg
      | Ok r ->
        let sigma, witness = Evd.fresh_global env sigma (GlobRef.ConstRef r) in
        let result = if Array.length args = 0 then witness else EConstr.mkApp (witness, args) in
        (* A discharged graph may have independent universe parameters.
           Reconcile its projection with this exact application, including
           the caller's explicit instance, before committing the trial. *)
        let open Trocq_rules in
        run (fun env _ ->
          let sigma, _ = Typing.type_of env sigma result in
          let r = inspect env sigma result in
          let sigma, mapped = apply env sigma (hierarchy "Param40.map") (arguments r) in
          match Reductionops.infer_conv ~pb:Conversion.CONV env sigma mapped term with
          | None -> reject "The graph does not realize this instance of the map."
          | Some sigma -> sigma,result)
      end
    | _ -> Tacticals.tclFAIL (Pp.str "Expected an application of a registered map."))

let () =
  let open Tac2externals in
  let open Tac2ffi in
  define { Tac2expr.mltac_plugin = "HoTTM.ua"; mltac_tactic = "map_graph" }
    (constr @-> tac constr) resolve
