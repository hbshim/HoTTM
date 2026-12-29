(* One interpretation of a checked constructor telescope. Section names
   are reserved before opening the context. Definitions contribute their
   values to later dependencies, but have no argument slots of their own. *)
open Names
open Declarations

type binder = {
  label : Name.t;
  var : Id.t Constr.binder_annot;
  ty : Constr.types;
  uses : Id.Set.t;
}

let id b = b.var.binder_name
let lambda b = Term.mkNamedLambda b.var b.ty

(* Open the checked telescope with fresh variables, so that moving an
   independent field cannot capture a section variable or a nested binder. *)
let telescope env context =
  let open Context.Rel.Declaration in
  let open_binder (avoid, subst) = function
    (* Defined parent projections contribute dependencies, never slots. *)
    | LocalDef (_,value,_) -> (avoid, Vars.substl subst value :: subst), None
    | LocalAssum (na, ty) ->
      let name = Namegen.next_name_away na.binder_name avoid in
      let ty = Vars.substl subst ty in
      let b = { label = na.binder_name; var = Context.map_annot (fun _ -> name) na;
                ty; uses = Environ.global_vars_set env ty } in
      (Id.Set.add name avoid, Constr.mkVar name :: subst), Some b
  in
  let avoid = Environ.ids_of_named_context_val (Environ.named_context_val env) in
  let (_,subst),bs = List.fold_left_map open_binder (avoid, []) (List.rev context) in
  List.filter_map Fun.id bs, subst

(* Dependencies point strictly left. One right-to-left pass also includes
   variables used only in the types of the retained arguments. *)
let closure binders needed =
  List.fold_right (fun b needed ->
    if Id.Set.mem (id b) needed then Id.Set.union b.uses needed else needed) binders needed

type analysis = {
  params : binder list;
  fields : binder list;
  result : Constr.types;
  indices : Constr.types list;
}

let inspect env ~nparams ~nindices context conclusion =
  let binders, subst = telescope env context in
  if List.length binders < nparams then
    CErrors.user_err (Pp.str "Checked constructor has too few parameters.");
  let params, fields = CList.chop nparams binders in
  let result = Vars.substl subst conclusion in
  let indices = if nindices = 0 then [] else
    let args = snd (Constr.decompose_app_list result) in
    if List.length args < nindices then
      CErrors.user_err (Pp.str "Checked constructor does not expose its result indices.");
    CList.skipn (List.length args - nindices) args in
  { params; fields; result; indices }

let constructor ?(name_slots=false) env mib mip k instance =
  let context, conclusion = mip.mind_nf_lc.(k) in
  let context = Vars.subst_instance_context instance context in
  (* For an existing ordinary constructor only its new Data type needs
     field names. Leave the source binder names and argument modes intact. *)
  let context = if not name_slots then context else
    let module D=Context.Rel.Declaration in
    let avoid=List.fold_left (fun s d -> match D.get_name d with
      | Name.Anonymous -> s | Name.Name n -> Id.Set.add n s) Id.Set.empty context in
    let avoid=ref avoid in
    let count=mip.mind_consnrealdecls.(k) in
    List.mapi (fun j d ->
      if j>=count || not (Name.is_anonymous (D.get_name d)) then d else
      let id=Namegen.next_ident_away (Id.of_string ("arg" ^ string_of_int (count-j))) !avoid in
      avoid:=Id.Set.add id !avoid;
      D.set_name (Name.Name id) d) context in
  let conclusion = Vars.subst_instance_constr instance conclusion in
  context, inspect env ~nparams:mib.mind_nparams ~nindices:mip.mind_nrealargs context conclusion

let dependencies fields b =
  let uses = closure fields b.uses in
  List.filter (fun arg -> Id.Set.mem (id arg) uses) fields
