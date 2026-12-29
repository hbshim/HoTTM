(* Inspect kernel declarations, including opaque proofs. As in the mathematical
   dependency audit, account for case annotations and primitive projections. *)
open Names
open Declarations
module Set = GlobRef.Set_env

let dependencies env opaque_access root =
  let seen = ref Set.empty in
  let add r = seen := Set.add r !seen in
  let rec visit t =
    let open Constr in
    begin match kind t with
    | Const (c,_) -> add (GlobRef.ConstRef c)
    | Ind (i,_) -> add (GlobRef.IndRef i)
    | Construct (c,_) -> add (GlobRef.ConstructRef c)
    | Case (ci,_,_,_,_,_,_) -> add (GlobRef.IndRef ci.ci_ind)
    | Proj (p,_,_) -> add (GlobRef.ConstRef (Projection.constant p))
    | _ -> ()
    end;
    iter visit t in
  begin match root with
  | GlobRef.ConstRef c ->
    let d = Environ.lookup_constant c env in
    visit d.const_type;
    Option.iter (fun (body,_,_) -> visit body) (Global.body_of_constant_body opaque_access d)
  | GlobRef.IndRef (m,i) ->
    let packet = (Environ.lookup_mind m env).mind_packets.(i) in
    visit packet.mind_user_arity;
    Array.iter visit packet.mind_user_lc
  | GlobRef.ConstructRef ((m,i),k) ->
    visit (Environ.lookup_mind m env).mind_packets.(i).mind_user_lc.(k-1)
  | GlobRef.VarRef id -> visit (Context.Named.Declaration.get_type (Environ.lookup_named id env))
  end;
  !seen

let check root expected ~opaque_access =
  let env = Global.env () in
  let root = Nametab.locate root in
  let direct = dependencies env opaque_access root in
  List.iter (fun g ->
    let wanted = Nametab.locate g in
    if not (Set.exists (Environ.QGlobRef.equal env wanted) direct) then
      CErrors.user_err Pp.(Printer.pr_global root ++ str " does not reference " ++ Printer.pr_global wanted))
    expected

(* Under -boot every dependency must resolve from source-only load paths.
   Also reject a hidden import that supplies no mathematical declarations. *)
let isolation () =
  List.iter (fun path ->
    let name = DirPath.to_string path in
    if List.exists (fun prefix -> String.starts_with ~prefix name)
          ["Corelib.";"elpi.";"Elpi.";"Trocq.Elpi."] then
      CErrors.user_err Pp.(str "Unexpected loaded library " ++ str name))
    (Library.loaded_libraries ())
