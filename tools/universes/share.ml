(* Optional final step for a generator with an already elaborated application.
   Never intern source syntax, implicit argument holes or fresh instances.
   Work in the caller's graph without updating the evar map. *)
open Constr

let rec eligible t = match kind t with
  | Const _ | Ind _ | Construct _ | Rel _ | Var _ | Sort _ -> true
  | App (f,args) -> eligible f && Array.for_all eligible args
  | _ -> false

(* Bound work even on a term with a large shared subgraph. *)
exception Too_large
let entries t =
  let remaining = ref 4096 and count = ref 0 in
  let rec visit t =
    decr remaining;
    if !remaining < 0 then raise Too_large;
    (match kind t with
     | Const (_,u) | Ind (_,u) | Construct (_,u) | Case (_,u,_,_,_,_,_) | Array (u,_,_,_) ->
       count := !count + snd (UVars.Instance.length u)
     | _ -> ());
    iter visit t in
  visit t; !count

let factor env original f args =
  let best = ref None and gain = ref 0 in
  let reason = ref "No eligible repeated argument with identical instances." in
  let seen = ref [] in
  let consider x =
    let cost = entries x in
    if cost > 0 && eligible x && not (List.exists (equal x) !seen) then begin
      seen := x :: !seen;
      let same y = eligible y && equal x y in
      let copies = Array.fold_left (fun n y -> if same y then n + 1 else n) 0 args in
      if copies > 1 then begin
        let ty = (Typeops.infer env x).Environ.uj_type in
        let saving = (copies - 1) * cost - entries ty in
        let q,u = Vars.sort_and_universes_of_constr x in
        let qt,ut = Vars.sort_and_universes_of_constr ty in
        if saving <= 0 then reason := "The let annotation would consume the saving."
        else if not (Sorts.QVar.Set.subset qt q && Univ.Level.Set.subset ut u) then
          reason := "The annotation would introduce a level or quality."
        else if saving > !gain then begin
          gain := saving;
          best := Some (x,ty,same,copies)
        end
      end
    end in
  (* Check the budget before doing any pairwise comparisons. *)
  ignore (entries original);
  Array.iter consider args;
  match !best with
  | None -> original, !reason
  | Some (x,ty,same,copies) ->
    let replace y = if same y then mkRel 1 else Vars.lift 1 y in
    let body = mkApp (Vars.lift 1 f, Array.map replace args) in
    let ann = Context.make_annot Names.Name.Anonymous (Relevanceops.relevance_of_term env x) in
    let result = mkLetIn (ann,x,ty,body) in
    if equal (Vars.subst1 x body) original then begin
      ignore (Typeops.infer env result);
      result, Printf.sprintf "Share %d copies, saving %d universe entries." copies !gain
    end else original, "Substitution did not recover the original application."

let share env sigma term =
  try match EConstr.to_constr_opt sigma term with
    | Some t ->
      (match kind t with
       | App (f,args) when Array.length args <= 256 ->
         let result,reason = factor (Environ.set_universes (Evd.universes sigma) env) t f args in
         (if result == t then term else EConstr.of_constr result), reason
       | App _ -> term, "More than 256 arguments."
       | _ -> term, "Expected an application.")
    | None -> term, "Unresolved existential variables."
  with
  | Too_large -> term, "Term or annotation exceeds the traversal budget."
  | e when CErrors.noncritical e -> term, "Could not verify sharing in the existing context."

let () =
  let open Ltac2_plugin in
  let open Tac2externals in
  let open Tac2ffi in
  let name mltac_tactic = { Tac2expr.mltac_plugin = "hottm-share.plugin"; mltac_tactic } in
  let run finish term = Proofview.Goal.enter_one (fun goal ->
    let result,reason = share (Proofview.Goal.env goal) (Proofview.Goal.sigma goal) term in
    Proofview.tclUNIT (finish result reason)) in
  define (name "share_arguments") (constr @-> tac constr)
    (run (fun result _ -> result));
  define (name "explain_sharing") (constr @-> tac unit)
    (run (fun _ reason -> Feedback.msg_notice (Pp.str reason)))
