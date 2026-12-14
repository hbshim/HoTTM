open Ltac2_plugin
open Proofview.Notations

(* Keep Rocq's occurrence traversal, numbering and binder lifting. A constant
   can unfold to a term where a universe parameter is irrelevant. In that
   case demanding equality of the two printed instances is too strong. *)
let abstract_selected src only numbers subject =
  Proofview.Goal.enter_one (fun goal ->
    let env = Proofview.Goal.env goal and sigma = Proofview.Goal.sigma goal in
    let standard = Find_subterm.make_eq_univs_test env sigma src in
    let match_fun depth sigma node =
      match standard.match_fun depth sigma node with
      | Ok _ as matched -> matched
      | Error () when EConstr.eq_constr_nounivs sigma src node ->
        if Reductionops.is_conv env sigma src node then Ok sigma
        else Stdlib.Option.to_result ~none:()
          (Reductionops.infer_conv ~pb:Conversion.CONV env sigma src node)
      | Error () -> Error () in
    let test = { standard with match_fun } in
    let occs = if only then Locus.OnlyOccurrences numbers else Locus.AllOccurrencesBut numbers in
    try
      let body = Find_subterm.replace_term_occ_modulo env sigma (Locus.AtOccs occs)
        test (fun () -> EConstr.mkRel 1) subject in
      match test.last_found with
      | None -> Proofview.tclUNIT None
      | Some _ ->
        let sigma = test.testing_state in
        let ty = Retyping.get_type_of env sigma src in
        let relevance = Retyping.relevance_of_term env sigma src in
        let binder = Context.make_annot Names.Name.Anonymous relevance in
        let family = EConstr.mkLambda (binder, ty, body) in
        let sigma, _ = Typing.type_of env sigma family in
        Proofview.Unsafe.tclEVARS sigma <*> Proofview.tclUNIT (Some family)
    with e when CErrors.noncritical e ->
      let e, info = Exninfo.capture e in Proofview.tclZERO ~info e)

let () =
  let open Tac2externals in
  let open Tac2ffi in
  define { Tac2expr.mltac_plugin = "HoTTM.rewrite"; mltac_tactic = "abstract_selected" }
    (constr @-> bool @-> list int @-> constr @-> tac (option constr))
    abstract_selected
