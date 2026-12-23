(* Persist only what Rocq does not know about a projection: the parent
   projections it came from and the actual predicate declared for it.
   Types, names, coercions and Arguments are read from the current state. *)
open Names
open Structures.Structure

(* A parent is a constant, outside the record projection table. Track
   these in declaration order across import, module substitution and End. *)
let parent_maps = Summary.ref ~name:"hottm-parent-maps" Indmap.empty
let parent_object = Libobject.(declare_object (superglobal_object
  "HoTTM parent maps"
  ~cache:(fun (ind,cs) -> parent_maps := Indmap.add ind cs !parent_maps)
  ~subst:(Some (fun (s,(ind,cs)) ->
    Mod_subst.subst_ind s ind,List.map (Mod_subst.subst_constant s) cs))
  ~discharge:Option.make))

let register_parents ind = function
  | [] -> ()
  | cs -> Lib.add_leaf (parent_object (ind,cs))

let parents ind = Option.default [] (Indmap.find_opt ind !parent_maps)

let metadata = Summary.ref ~name:"hottm-field-origins" Cmap.empty
let field_object = Libobject.(declare_object (superglobal_object
  "HoTTM field origins"
  ~cache:(List.iter (fun (c,info) -> metadata := Cmap.add c info !metadata))
  ~subst:(Some (fun (s,fields) ->
    let subst = Mod_subst.subst_constant s in
    List.map (fun (c,(source,pred)) -> subst c,(Option.map subst source,subst pred)) fields))
  ~discharge:Option.make))

(* Keep the existing library object readable. Only a branching origin
   needs additional metadata, including the two parent slot names when
   the same structure occurs more than once. *)
let branches = Summary.ref ~name:"hottm-shared-origins" Cmap.empty
let shared_object = Libobject.(declare_object (superglobal_object
  "HoTTM shared field origins"
  ~cache:(fun (c,paths) -> branches := Cmap.add c paths !branches)
  ~subst:(Some (fun (s,(c,paths)) ->
    let subst = Mod_subst.subst_constant s in
    subst c, List.map (fun (slot,p) -> slot,subst p) paths))
  ~discharge:Option.make))

let register ind origins predicates =
  match Structures.Structure.find ind with
  | exception Not_found -> () (* Constructor syntax without projections. *)
  | record ->
    let field p = match p.proj_true,p.proj_body,p.proj_name with
      | true,Some c,Name id ->
        let source = match Id.Map.find_opt id origins with
          | Some ((_,first)::rest as paths) ->
            if rest <> [] then Lib.add_leaf (shared_object (c,paths));
            Some first
          | _ -> None in
        Some (c,(source,Id.Map.find id predicates))
      | _ -> None in
    Lib.add_leaf (field_object (List.filter_map field record.projections))

let print q =
  let open Pp in
  let error () = CErrors.user_err ?loc:q.CAst.loc
    (Libnames.pr_qualid q ++ str " is not a registered structure with projections.") in
  let record =
    try match Smartlocate.global_of_extended_global (Nametab.locate_extended q) with
      | Some (GlobRef.IndRef ind) when Structure_literal.is_owner ind -> Structures.Structure.find ind
      | _ -> error ()
    with Not_found -> error () in
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let projection c =
    let avoid = Id.Set.singleton (Label.to_id (Constant.label c)) in
    Libnames.pr_qualid (Nametab.shortest_qualid_of_global avoid (GlobRef.ConstRef c)) in
  let signature gr =
    let label = match gr with GlobRef.ConstRef c -> projection c | _ -> Printer.pr_global gr in
    let ty = fst (Typeops.type_of_global_in_context env gr) in
    let ty = Arguments_renaming.rename_type ty gr in
    let statuses = Impargs.select_stronger_impargs (Impargs.implicits_of_global gr) in
    let names = try Arguments_renaming.arguments_names gr with Not_found ->
      List.map (fun (n,_,_) -> n) (Impargs.compute_implicits_names env sigma (EConstr.of_constr ty)) in
    let arg i n =
      match Stdlib.Option.join (List.nth_opt statuses i) with
      | None -> Name.print n
      | Some s ->
        let n,_,_ = s.impl_pos in
        if s.impl_max then str "{" ++ Name.print n ++ str "}" else str "[" ++ Name.print n ++ str "]" in
    let impargs = List.map Impargs.binding_kind_of_status statuses in
    hov 2 (label ++ str " :" ++ spc () ++ Printer.pr_ltype_env env sigma ~impargs ty)
    ++ (if names = [] then mt () else
        fnl () ++ hov 4 (str "  Arguments " ++ prlist_with_sep spc Fun.id (List.mapi arg names))) in
  let rec origins c = match Cmap.find_opt c !branches with
    | Some paths ->
      let branch (slot,parent) =
        Name.print slot ++ str " (" ++ projection parent ++ origins parent ++ str ")" in
      str " from " ++ prlist_with_sep (fun () -> str " and ") branch paths
    | None ->
      match Cmap.find_opt c !metadata with
      | Some (Some parent,_) -> str " from " ++ projection parent ++ origins parent
      | _ -> mt () in
  let describe stored name c =
    let gr = GlobRef.ConstRef c in
    let predicate = match Cmap.find_opt c !metadata with
      | Some (_,pred) -> fnl () ++ str "  Predicate " ++ projection pred
      | None -> mt () in
    (if stored then str "Field " else str "Parent ") ++ Name.print name ++ origins c ++
    (if Coercionops.coercion_exists gr then str " (coercion)" else mt ()) ++ fnl () ++
    str "  " ++ signature gr ++ predicate in
  let field p = match p.proj_body with
    | Some c -> describe p.proj_true p.proj_name c
    | None -> error () in
  let parent c = describe false (Name (Label.to_id (Constant.label c))) c in
  let stored = List.filter (fun p -> p.proj_true) record.projections in
  Feedback.msg_notice (str "Structure " ++ signature (GlobRef.IndRef record.name) ++ fnl () ++
    str "Fields {| " ++ prlist_with_sep (fun () -> str "; ")
      (fun p -> Name.print p.proj_name) stored ++ str " |}" ++ fnl () ++
    prlist_with_sep fnl Fun.id (List.map field record.projections @ List.map parent (parents record.name)))
