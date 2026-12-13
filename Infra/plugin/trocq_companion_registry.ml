(* Register equivalence companions as persistent Rocq library objects for Trocq. *)
open Names

(* Elpi's accumulated clauses cannot substitute kernel names when a module
   functor is applied. Keep this Trocq predicate in a Rocq library object so
   section discharge, Require, module substitution and Back follow Rocq. *)
let entries = Summary.ref ~name:"hottm-equiv-companions" Cmap.empty
let entry =
  let cache (p, e) = entries := Cmap.add p e !entries in
  let subst (s, (p, e)) = Mod_subst.subst_constant s p, Mod_subst.subst_constant s e in
  Libobject.declare_object (Libobject.superglobal_object "HoTTM equivalence companion"
    ~cache ~subst:(Some subst) ~discharge:(fun pair -> Some pair))

let register path companion = Lib.add_leaf (entry (path, companion))

let find path =
  let env = Global.env () in
  let arity c = UVars.AbstractContext.size (Environ.constant_context env c) in
  match Cmap.find_opt path !entries with
  | Some e when Environ.mem_constant e env && arity path = arity e -> Some e
  | _ -> None

let _ =
  let open Elpi.API in
  let open BuiltIn in
  let open BuiltInPredicate in
  let open Notation in
  let gref = Elpi_plugin.Rocq_elpi_HOAS.gref in
  declare ~file_name:"hottm-companions" [
    MLCode (Pred ("trocq.db.equiv-companion",
      In (gref, "Path", Out (gref, "Companion", Easy "Registered computational companion of a type equality.")),
      (fun path _ ~depth:_ -> match path with
        | GlobRef.ConstRef p ->
          (match find p with Some e -> !: (GlobRef.ConstRef e) | None -> raise No_clause)
        | _ -> raise No_clause)), DocAbove)]
