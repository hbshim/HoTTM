(* Read checked introduction types, including the ordinary inductive
   hidden under a point-only presentation. An argument list supplies no
   descent theorem and must never by itself install a projection. *)
open Names
open Hit_plan
module C = Hottm_predicates.Checked_constructor

let shape env ~owner ~polynomial ~nparams ~nindices spec op =
  let reference suffix =
    Nametab.locate (Libnames.qualid_of_string (owner ^ "." ^ suffix)) in
  if polynomial then begin
    match reference ("sf__Data." ^ op.n) with
    | GlobRef.ConstructRef (ind,j) ->
      let mib,mip = Inductive.lookup_mind_specif env ind in
      let sigma,family = Evd.fresh_global env (Evd.from_env env) (GlobRef.IndRef ind) in
      let _,instance = Constr.destInd (EConstr.to_constr sigma family) in
      if mib.Declarations.mind_nparams <> nparams || mip.Declarations.mind_nrealargs <> nindices then
        fail ("The checked parameter or index count differs for " ^ spec.h);
      snd (C.constructor env mib mip (j-1) instance)
    | _ -> fail ("Expected a checked point constructor for " ^ op.n)
  end else begin
    let sigma,value = Evd.fresh_global env (Evd.from_env env) (reference op.n) in
    let ty = EConstr.to_constr sigma (Retyping.get_type_of env sigma value) in
    let context,result = Term.decompose_prod_decls ty in
    C.inspect env ~nparams ~nindices context result
  end

let validate ~preview ~qualified ~indexed spec =
  let owner = if qualified then spec.h else spec.h ^ "_HIT" in
  let env = Global.env () in
  let polynomial = List.for_all (fun op -> op.dim=0) spec.ops in
  let nparams = List.length spec.params in
  let point op =
    let nindices = if indexed then 1 else 0 in
    let a = shape env ~owner ~polynomial ~nparams ~nindices spec op in
    if List.length a.fields <> List.length op.bs then
      fail ("Checked argument count differs for point " ^ spec.h ^ "." ^ op.n);
    if preview then begin
      let id b = Id.to_string (C.id b) in
      let label b =
        let deps = C.dependencies a.fields b in
        if deps=[] then id b else id b ^ " depends on " ^ String.concat ", " (List.map id deps) in
      let uses idx =
        let vars = C.closure a.fields (Environ.global_vars_set env idx) in
        match List.filter (fun b -> Id.Set.mem (C.id b) vars) a.fields with
        | [] -> "index independent of fields"
        | bs -> "index depends on " ^ String.concat ", " (List.map id bs) in
      let info = List.map label a.fields @ List.map uses a.indices in
      let header = fmt "Checked point %s.%s [parameters=%d, indices=%d]"
        spec.h op.n (List.length a.params) (List.length a.indices) in
      Feedback.msg_notice (Pp.str (String.concat "; " (header :: info)))
    end in
  List.iter point (level spec 0)
