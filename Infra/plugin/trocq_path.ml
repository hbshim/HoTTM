(* Choose the graph at the path's actual universe instance. Only a registered
   companion (or the foundational funext) permits computational transfer. *)
open Names
open Ltac2_plugin
open Proofview.Notations

let locate name = Nametab.locate_constant (Libnames.qualid_of_string name)
let is env c name = Environ.QConstant.equal env c (locate name)
let apply f args = if Array.length args = 0 then f else EConstr.mkApp (f, args)

let rec graph env sigma reversed path =
  let open EConstr in
  let head, args = decompose_app sigma path in
  match kind sigma head with
  | Const (c, _) when is env c "HoTTM.Foundation.Equality.Eq.inv" && Array.length args = 4 ->
    graph env sigma (not reversed) args.(3)
  | Const (c, u) ->
    let companion = Trocq_companion_registry.find c in
    if Option.is_empty companion && not (is env c "HoTTM.Foundation.Equivalence.funext")
    then None else
    let ua, spine = decompose_app sigma (Reductionops.whd_all env sigma path) in
    begin match kind sigma ua, spine with
    | Const (k, _), [|a; b; actual|] when is env k "HoTTM.Foundation.Equivalence.ua" ->
      let e = match companion with
        | Some d -> Some (apply (mkConstU (d, u)) args)
        | None ->
          match kind sigma (fst (decompose_app sigma actual)) with
          | Const (d, _) when is env d "HoTTM.Foundation.Equivalence.funext_equiv" -> Some actual
          | _ -> None in
      begin match e with
      | None -> None
      | Some e ->
        let sigma, _ = Typing.type_of env sigma e in
        match Reductionops.infer_conv ~pb:Conversion.CONV env sigma actual e with
        | None -> None
        | Some sigma -> Some (sigma, a, b, e, reversed)
      end
    | _ -> None
    end
  | _ -> None

(* Compare under binders without letting a locally bound variable escape.
   Each comparison is a trial. Only the selected graph commits constraints. *)
let rank env sigma subject endpoint =
  let matches t = Option.has_some (Reductionops.infer_conv ~pb:Conversion.CONV env sigma t endpoint) in
  let exception Found in
  let rec visit depth t =
    if EConstr.Vars.noccur_between sigma 1 depth t
       && matches (EConstr.Vars.lift (-depth) t) then raise Found;
    EConstr.iter_with_binders sigma succ visit depth t in
  if matches subject then 2 else
    try EConstr.iter_with_binders sigma succ visit 0 subject; 0 with Found -> 1

let select path fallback subject =
  Proofview.Goal.enter_one (fun goal ->
    let env = Proofview.Goal.env goal and sigma = Proofview.Goal.sigma goal in
    match graph env sigma false path with
    | None -> Proofview.tclUNIT fallback
    | Some (sigma, a, b, e, reversed) ->
      let left = rank env sigma subject a and right = rank env sigma subject b in
      if left = right && left > 0 then
        Tacticals.tclFAIL (Pp.str "Both path endpoints match. Specify the orientation with 'using' and the equivalence.")
      else
        let build sigma name value =
          let sigma, fn = Evd.fresh_global env sigma (GlobRef.ConstRef (locate name)) in
          let term = apply fn [|a; b; value|] in
          let sigma, _ = Typing.type_of env sigma term in sigma, term in
        let sigma, direct = build sigma "Trocq.Common.equiv_to_param" e in
        let sigma, result = if right > left || (right = 0 && left = 0 && reversed)
          then build sigma "Trocq.Hierarchy.Param44_sym" direct else sigma, direct in
        Proofview.Unsafe.tclEVARS sigma <*> Proofview.tclUNIT result)

let () =
  let open Tac2externals in
  let open Tac2ffi in
  define { Tac2expr.mltac_plugin = "HoTTM.ua"; mltac_tactic = "path_graph" }
    (constr @-> constr @-> constr @-> tac constr) select
