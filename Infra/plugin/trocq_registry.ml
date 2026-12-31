(* Qualified witness identity and locality are independent of coercions.
   Never cache a universe instance or a trial evar map in the registry. *)
open Names
open Hottm_ua.Trocq_rules

type reference = GlobRef.t
type entry =
  | Rule of reference option * reference
  | Lift of reference * (Hottm_ua.Trocq_class.strength * Hottm_ua.Trocq_class.strength) * reference
  | Binary of reference * reference
  | Extensionality of reference * reference
  | Encoding of reference * reference

let entries = Summary.ref ~name:"hottm-native-transfer" []
let map_refs f = function
  | Rule (label,w) -> Rule (Option.map f label,f w)
  | Lift (h,c,w) -> Lift (f h,c,f w)
  | Binary (h,w) -> Binary (f h,f w)
  | Extensionality (a,b) -> Extensionality (f a,f b)
  | Encoding (a,b) -> Encoding (f a,f b)
let cache e = if not (List.mem e !entries) then entries := e :: !entries
let subst (s,e) = map_refs (Globnames.subst_global_reference s) e
let exported = Libobject.declare_object (Libobject.global_object "HoTTM transfer rule"
  ~cache ~subst:(Some subst) ~discharge:Option.make)
let local = Libobject.declare_object (Libobject.local_object_nodischarge
  "HoTTM local transfer rule" ~cache)
let add locality e =
  let local_scope = locality = Some true || (locality = None && Lib.sections_are_opened ()) in
  Lib.add_leaf ((if local_scope then local else exported) e)

let classification env sigma ty =
  let head, args = EConstr.decompose_app sigma ty in
  if Array.length args <> 2 then None else
  let open Hottm_ua.Trocq_class in
  List.find_opt (fun c -> EConstr.isRefX env sigma
    (locate (hierarchy (param c ^ ".Rel"))) head) all

(* [w] can be a relation, a displayed family or a proof of compatibility.
   A compatibility judgement has its two endpoints as its final arguments. *)
let conclusion env sigma ty =
  let _, args = EConstr.decompose_app sigma ty in
  let n = Array.length args in
  if n < 2 then reject "Expected a relation or a compatibility witness.";
  classification env sigma ty, args.(n-2), args.(n-1)

(* A predicate now returns a bundle. Index its displayed relation by
   the predicate and its arguments, rather than by the common projection.
   Only lookup strips the projection. The proof still has to relate the
   original carrier terms, including all their universe instances. *)
let endpoint env sigma term =
  let head,args as app = EConstr.decompose_app sigma term in
  match args with
  | [|p|] when List.exists (fun projection ->
      EConstr.isRefX env sigma (locate ("HoTTM.Foundation.Equality." ^ projection)) head)
      ["HProp.carrier"; "HSet.carrier"] -> EConstr.decompose_app sigma p
  | _ -> app

let describe env sigma w =
  let ty = Retyping.get_type_of env sigma w in
  let binders, result = EConstr.decompose_prod sigma ty in
  if List.length binders mod 3 <> 0 then
    reject "A displayed rule requires triples of source, target and relatedness evidence.";
  let strength,src,dst = conclusion env sigma result in
  let head t = fst (endpoint env sigma t) in
  List.length binders / 3, strength, head src, head dst

let register locality label refs =
  let env = Global.env () in
  List.iter (fun name ->
    let w = Nametab.locate name in
    let sigma, term = Evd.fresh_global env (Evd.from_env env) w in
    let _, _, src, _ = describe env sigma term in
    if not (EConstr.isRef sigma src) then reject "A transfer rule requires a named source head.";
    add locality (Rule (label,w))) refs

(* Some mathematical interfaces publish the individual projections. Name
   those on request without inserting any more default search candidates.
   A displayed relation must be weakened under its whole telescope. *)
let weakening_declarations reference =
  let open Hottm_ua.Trocq_class in
  let source = Nametab.locate reference in
  let instance () =
    let env = Global.env () in
    let sigma, value = Evd.fresh_global env (Evd.from_env env) source in
    let context, _ = EConstr.decompose_prod_decls sigma (Retyping.get_type_of env sigma value) in
    let local = EConstr.push_rel_context context env in
    let args = Context.Rel.instance EConstr.mkRel 0 context in
    let term = if Array.length args = 0 then value else EConstr.mkApp (value,args) in
    local, sigma, context, inspect local sigma term in
  let _, _, _, r = instance () in
  List.filter_map (fun c ->
    if c = r.strength || combine r.strength c <> r.strength then None else
      let name = Nameops.add_suffix (Libnames.qualid_basename reference)
          ("_weakened_to_" ^ suffix c) in
      Declare.check_exists name;
      Some (name, fun () ->
      let local, sigma, context, original = instance () in
      let sigma, result = weaken local sigma original c in
      let body = EConstr.it_mkLambda_or_LetIn result.witness context in
      let env = Global.env () in
      let sigma, ty = Typing.type_of env sigma body in
      let info = Declare.Info.make ~poly:(Environ.is_polymorphic env source) () in
      let loc = reference.CAst.loc in
      let cinfo = Declare.CInfo.make ?loc ~name ~typ:(Some ty) () in
      let target = Declare.declare_definition ~info ~cinfo ~opaque:false ~body sigma in
      let bindings (_,args) = List.map (fun arg -> Name.Anonymous, Impargs.binding_kind_of_status arg) args in
      Impargs.set_implicits false target (List.map bindings (Impargs.implicits_of_global source));
      Dumpglob.dump_definition (CAst.make ?loc name) false "def")) all

let weakenings references =
  let definitions = List.concat_map weakening_declarations references in
  let unique names (name,_) =
    if Id.Set.mem name names then reject ("Duplicate weakening " ^ Id.to_string name);
    Id.Set.add name names in
  ignore (List.fold_left unique Id.Set.empty definitions);
  List.iter (fun (_,declare) -> declare ()) definitions

let register_proofs locality ext a b =
  let env = Global.env () in
  let x = Nametab.locate a and y = Nametab.locate b in
  if not (Environ.is_polymorphic env x && Environ.is_polymorphic env y) then
    reject "Expected polymorphic witnesses.";
  let sigma, first = Evd.fresh_global env (Evd.from_env env) x in
  let sigma, second = Evd.fresh_global env sigma y in
  let signature = if ext then "Trocq.Stdlib.funext_beta_rule"
                  else "Trocq.TypeWitness.relation_transport_section" in
  let sigma, ty = apply env sigma signature [first] in
  ignore (Typing.check env sigma second ty);
  add locality (if ext then Extensionality (x,y) else Encoding (x,y))

let proofs ext =
  let candidates = List.filter_map (function
    | Extensionality (x,y) when ext -> Some (x,y)
    | Encoding (x,y) when not ext -> Some (x,y)
    | _ -> None) !entries in
  match candidates with
  | [p] -> p
  | [] -> reject (if ext then "Register funext and its beta law." else "Register relation paths and their section.")
  | _ -> reject "Ambiguous registered proof pair."

let print source =
  let env = Global.env () in
  List.iter (function
    | Rule (label,w) ->
      let sigma, term = Evd.fresh_global env (Evd.from_env env) w in
      let _, level, src, dst = describe env sigma term in
      if Option.cata (fun g -> EConstr.isRefX env sigma g src) true source then
        let strength = Option.cata Hottm_ua.Trocq_class.param "compatibility" level in
        Feedback.msg_notice Pp.(Printer.pr_econstr_env env sigma src ++ str " -> " ++
          Printer.pr_econstr_env env sigma dst ++ str (" (" ^ strength ^ ") ") ++
          Printer.pr_global w ++ Option.cata (fun l -> str " with " ++ Printer.pr_global l) (str "") label)
    | _ -> ()) !entries


let already_derived reference prefix relation =
  let env = Global.env () in
  let same = Environ.QGlobRef.equal env in
  let head = Nametab.locate reference in
  let local name = Nametab.locate (Libnames.qualid_of_string name) in
  let active = List.filter_map (function
    | Binary (g,w) when same head g -> Some w
    | _ -> None) !entries in
  match active with
  | [] -> false
  | [w] ->
    let expected name g = try same (local name) g with Not_found -> false in
    if expected relation w && List.for_all (fun c ->
      List.exists (function
        | Lift (h,d,r) when same h head && c=d -> expected (prefix ^ "_rel" ^ Hottm_ua.Trocq_class.suffix c) r
        | _ -> false) !entries) Hottm_ua.Trocq_class.all then true
    else reject "This inductive already has a different registered binary translation."
  | _ -> reject "Ambiguous binary translations for this inductive."

let derived reference name constructors prefix =
  let head = Nametab.locate reference in
  let local name = Nametab.locate (Libnames.qualid_of_string name) in
  let record g name = add None (Binary (g,local name)) in
  record head name;
  List.iter (fun (ctor,id) -> record (local ctor) id) constructors;
  List.iter (fun c ->
    let witness = local (prefix ^ "_rel" ^ Hottm_ua.Trocq_class.suffix c) in
    add None (Lift (head,c,witness))) Hottm_ua.Trocq_class.all

let check_binary src dst =
  let env = Global.env () in
  let same = Environ.QGlobRef.equal env in
  let src = Nametab.locate src and dst = Nametab.locate dst in
  if not (List.exists (function Binary (x,y) -> same x src && same y dst | _ -> false) !entries)
  then reject "The requested binary translation is not registered."

let check_lift src dst =
  let env = Global.env () in
  let same = Environ.QGlobRef.equal env in
  let src = Nametab.locate src and dst = Nametab.locate dst in
  let sigma,w = Evd.fresh_global env (Evd.from_env env) dst in
  let _,strength,_,_ = describe env sigma w in
  if not (List.exists (function
    | Lift (h,c,r) -> same src h && same dst r && Some c=strength
    | _ -> false) !entries)
  then reject "This is not the registered lifting at the requested class."
