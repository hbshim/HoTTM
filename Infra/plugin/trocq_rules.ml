(* The directional order and function rules follow Cohen, Crance and
   Mahboubi, Trocq, sections 3–4. The checked witnesses live in the
   corresponding Trocq Gallina modules. No change of underlying relation
   is permitted when a rule asks for less evidence. *)
open Names
open Ltac2_plugin
open Proofview.Notations

open Trocq_class

type relation = { source : EConstr.t; target : EConstr.t;
                  strength : strength * strength; witness : EConstr.t }
let hierarchy name = "Trocq.Hierarchy." ^ name
let locate name = Nametab.locate (Libnames.qualid_of_string name)
let reject msg = CErrors.user_err (Pp.str msg)

let requested name =
  match List.find_opt (fun c -> Id.to_string name = param c) all with
  | Some c -> c
  | None -> reject "Expected a class such as Param2a0."

(* Each edge is an actual forgetful projection in Hierarchy. In particular
   Into and Out are incomparable. Fix the route through Into for Both -> One. *)
let rec route m n =
  if m = n then [] else
  match m, n with
  | Coherent, _ -> Both :: route Both n
  | Both, Out -> [Out]
  | Both, _ -> Into :: route Into n
  | (Into | Out), _ -> One :: route One n
  | One, Zero -> [Zero]
  | _ -> reject ("Cannot weaken class " ^ string m ^ " to " ^ string n ^ ".")

let fresh env sigma name = Evd.fresh_global env sigma (locate name)

let checked env sigma fn args =
  let value = EConstr.mkApp (fn, Array.of_list args) in
  let sigma, _ = Typing.type_of env sigma value in sigma, value

let apply env sigma name args =
  let sigma, fn = fresh env sigma name in
  checked env sigma fn args

let inspect env sigma witness =
  let ty = Retyping.get_type_of env sigma witness in
  let head, args = EConstr.decompose_app sigma (Reductionops.whd_all env sigma ty) in
  match EConstr.kind sigma head, args with
  | Ind (ind, _), [|source; target|] ->
    let matches c = match locate (hierarchy (param c ^ ".Rel")) with
      | GlobRef.IndRef i -> Environ.QInd.equal env ind i
      | _ -> false in
    begin match List.find_opt matches all with
    | Some strength -> {source; target; strength; witness}
    | None -> reject "Expected a Trocq ParamMN relation."
    end
  | _ -> reject "Expected an instantiated Trocq ParamMN relation."

let arguments r = [r.source; r.target; r.witness]

let weaken env sigma r (a,b) =
  let m,n = r.strength in
  let step (sigma,r) strength =
    let name = hierarchy ("forget_" ^ suffix r.strength ^ "_" ^ suffix strength) in
    let sigma, witness = apply env sigma name (arguments r) in
    sigma, {r with strength; witness} in
  let left = List.map (fun u -> u,n) (route m a) in
  let right = List.map (fun v -> a,v) (route n b) in
  List.fold_left step (sigma,r) (left @ right)

let converse env sigma r =
  let m,n = r.strength in
  let sigma, witness = apply env sigma (hierarchy (param r.strength ^ "_sym")) (arguments r) in
  sigma, {source=r.target; target=r.source; strength=(n,m); witness}

(* The inner and outer extensionality arguments have distinct universe
   instances. The beta witness is checked against the first one. *)
let function_rule ?proofs env sigma ~dependent ((m,n) as output) input b b' fiber =
  let sigma, input = weaken env sigma input (domain dependent output) in
  let kind = if dependent then "forall" else "arrow" in
  let name = "Trocq.Param_" ^ kind ^ "." ^ param output ^ "_" ^ kind in
  let ext sigma = match proofs with
    | None -> fresh env sigma "HoTTM.Foundation.Equivalence.eq_of_pt_eq"
    | Some (r,_) -> Evd.fresh_global env sigma r in
  let beta sigma = match proofs with
    | None -> fresh env sigma "HoTTM.Foundation.Equivalence.happly_funext"
    | Some (_,r) -> Evd.fresh_global env sigma r in
  let sigma, fn, proofs =
    if strong m || strong n then
      let sigma, fn = fresh env sigma (name ^ "_ext") in
      let sigma, inner = ext sigma in
      if m = Coherent || n = Coherent then
        let sigma, outer = ext sigma in
        let sigma, beta = beta sigma in
        sigma, fn, [inner;outer;beta]
      else sigma, fn, [inner]
    else let sigma, fn = fresh env sigma name in sigma, fn, [] in
  checked env sigma fn (proofs @ arguments input @ [b;b';fiber])

let run f =
  Proofview.Goal.enter_one (fun goal ->
    let env = Proofview.Goal.env goal and sigma = Proofview.Goal.sigma goal in
    try
      let sigma, term = f env sigma in
      Proofview.Unsafe.tclEVARS sigma <*> Proofview.tclUNIT term
    with e when CErrors.noncritical e ->
      let e, info = Exninfo.capture e in Proofview.tclZERO ~info e)

let () =
  let open Tac2externals in
  let open Tac2ffi in
  let name mltac_tactic = { Tac2expr.mltac_plugin = "HoTTM.ua"; mltac_tactic } in
  define (name "weaken") (ident @-> constr @-> tac constr)
    (fun c w -> run (fun env sigma ->
       let sigma, r = weaken env sigma (inspect env sigma w) (requested c) in sigma,r.witness));
  define (name "converse") (constr @-> tac constr)
    (fun w -> run (fun env sigma ->
       let sigma, r = converse env sigma (inspect env sigma w) in sigma,r.witness));
  define (name "function_rule")
    (bool @-> ident @-> constr @-> constr @-> constr @-> constr @-> tac constr)
    (fun dependent c w b b' fiber -> run (fun env sigma ->
       function_rule env sigma ~dependent (requested c) (inspect env sigma w) b b' fiber))
