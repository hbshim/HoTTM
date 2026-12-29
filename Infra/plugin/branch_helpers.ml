(* Branches of an already checked inductive. The family, its constructors
   and the native elimination restrictions are never redeclared. *)
open Names
open Declarations

type phase = Now | Deferred | Resolve
type registration = { ctor : constructor; data : inductive; indexed : bool; pack : Constant.t option }

let pending = Summary.ref ~name:"hottm-branch-helpers" []
let same a b = Environ.QGlobRef.equal (Global.env ()) a b
let find ctor = List.find_opt (fun r ->
  same (GlobRef.ConstructRef ctor) (GlobRef.ConstructRef r.ctor)) !pending
let issue ctor msg = CErrors.user_err Pp.(str msg ++ str " for " ++ Printer.pr_global (GlobRef.ConstructRef ctor))
let install r =
  match find r.ctor with
  | None -> pending := r :: !pending
  | Some prev ->
    if not (same (GlobRef.IndRef r.data) (GlobRef.IndRef prev.data)) then
      issue r.ctor "Conflicting branch data";
    match prev.pack,r.pack with
    | None,Some _ -> pending:=r::List.filter (fun x -> x!=prev) !pending
    | Some c,Some d when not (same (GlobRef.ConstRef c) (GlobRef.ConstRef d)) ->
      issue r.ctor "Conflicting packers"
    | _ -> ()

let registration = Libobject.declare_object
  (Libobject.superglobal_object "HoTTM constructor helpers"
    ~cache:install ~discharge:Option.make ~subst:(Some (fun (s,r) ->
      {indexed=r.indexed;ctor=Mod_subst.subst_constructor s r.ctor;data=Mod_subst.subst_ind s r.data;
       pack=Option.map (Mod_subst.subst_constant s) r.pack})))
let check () = List.iter (fun r -> if r.indexed && Option.is_empty r.pack then
  issue r.ctor "Unresolved index helpers") !pending

let resolve ((ind,_) as ctor) =
  let mib,mip=Global.lookup_inductive ind in
  let open Derive_inductive_predicates in
  let sigma,u,decl,poly,_,{params;fields;indices;_}=analyze ~branch:true ~prod:true ctor in
  Constructor_branch.indexed ctor mip sigma u decl poly params fields indices
    (Constructor_branch.statuses ind mib.mind_nparams)

let execute ~loc state text =
  let open Vernactypes in
  let entry=Procq.eoi_entry Pvernac.Vernac_.vernac_control in
  let raw=Procq.parse_string entry (text ^ ".") in
  let syn=Synterp.synterp_control ~intern:Vernacinterp.fs_intern raw in
  let v=syn.CAst.v in
  state:=fst (Vernactypes.run (Vernacentries.translate_vernac ~loc ~atts:v.attrs v.expr) !state)

(* The public point-only declaration exports an eta expansion of its
   ordinary inductive. Verify the head and every argument. Following a
   general reduction here would expose the model of a higher signature. *)
let ordinary q =
  let bad ()=CErrors.user_err Pp.(str "Expected an ordinary inductive at " ++ Libnames.pr_qualid q) in
  match Nametab.locate q with
  | GlobRef.IndRef i -> i
  | GlobRef.ConstRef c ->
    let rec eta n t=match Constr.kind t with
      | Constr.Lambda (_,_,b) -> eta (n+1) b
      | _ ->
        let h,args=Constr.decompose_app_list t in
        match Constr.kind h with
        | Constr.Ind (((mi,_) as i),_)
          when ModPath.equal (MutInd.modpath mi)
            (ModPath.MPdot (Constant.modpath c,Label.make "sf__Data")) &&
            Label.equal (MutInd.label mi) (Constant.label c) &&
            List.length args=n &&
            List.for_all2 Constr.equal args (List.init n (fun k -> Constr.mkRel (n-k))) -> i
        | _ -> bad () in
    (match (Global.lookup_constant c).const_body with Def t -> eta 0 t | _ -> bad ())
  | _ -> bad ()

let generate phase q =
  let open Vernactypes in
  typed_vernac {ignore_state with proof=Proof.Reject;prog=Prog.Read} (fun st ->
    if Lib.sections_are_opened () then CErrors.user_err (Pp.str "Derive branches outside sections.");
    let ind=ordinary q in
    let mib,mip=Global.lookup_inductive ind in
    if mib.mind_finite=CoFinite then CErrors.user_err (Pp.str "A coinductive does not have ordinary branch helpers.");
    let indexed=mip.mind_nrealargs>0 in
    if not indexed && phase<>Now then CErrors.user_err (Pp.str "Only indexed families have pending index helpers.");
    let loc=Option.default (Loc.initial Loc.ToplevelInput) q.CAst.loc in
    let state=ref {prog=NeList.singleton st.prog;proof=None;opaque_access=()} in
    let command=execute ~loc state in
    let module_ id run =
      let n=Id.to_string id in command ("Module " ^ n); run (); command ("End " ^ n) in
    let local id=Nametab.locate (Libnames.qualid_of_string id) in
    let branch k id =
      let ctor=ind,k+1 in
      let previous=find ctor in
      module_ id (fun () ->
        let data=match phase,previous with
          | Resolve,Some {pack=None;data;_} ->
            let path=Libnames.string_of_path (Nametab.path_of_global (GlobRef.IndRef data)) in
            command ("Export " ^ String.sub path 0 (String.rindex path '.'));
            resolve ctor;
            data
          | Resolve,None -> issue ctor "No deferred declaration"
          | Resolve,Some _ -> issue ctor "Index helpers already resolved"
          | _,Some _ -> issue ctor "Branch helpers already exist"
          | _,None when Option.has_some (Structure_literal.domain ctor) ->
            issue ctor "Branch data already exists"
          | _,None ->
            let syntax=CAst.make (Constrexpr.CRef (q,None)) in
            Constructor_branch.declare_branch ~ordinary:true ~defer:(phase=Deferred)
              ~syntax ~register:ignore ctor;
            Globnames.destIndRef (local "Data") in
        let pack=if indexed && phase<>Deferred then Some (Globnames.destConstRef (local "pack")) else None in
        Lib.add_leaf (registration {ctor;data;indexed;pack})) in
    let contents () = Array.iteri branch mip.mind_consnames in
    if Array.length mip.mind_consnames>0 then begin
      match Lib.current_mp () with
      | ModPath.MPdot (_,n) when Label.equal n (Label.of_id mip.mind_typename) -> contents ()
      | _ -> module_ mip.mind_typename contents
    end;
    no_state)

(* Resolution is explicit at the stage that introduces transport. Only
   branches marked Deferred take part. A failed batch rolls back as a
   single vernacular command. *)
let resolve_pending () =
  let open Vernactypes in
  typed_vernac {ignore_state with proof=Proof.Reject;prog=Prog.Read} (fun st ->
    let state=ref {prog=NeList.singleton st.prog;proof=None;opaque_access=()} in
    let loc=Loc.initial Loc.ToplevelInput in
    List.iter (fun r ->
      let i,k=r.ctor in
      if k=1 && r.indexed && Option.is_empty r.pack then
        let name=Libnames.string_of_path (Nametab.path_of_global (GlobRef.IndRef i)) in
        execute ~loc state ("Resolve Branches " ^ name)) (List.rev !pending);
    check ();
    no_state)
