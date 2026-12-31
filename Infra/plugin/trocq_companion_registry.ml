(* Register equivalence companions as persistent Rocq library objects for Trocq. *)
open Names

(* Store both kernel names in a library object so functor application
   substitutes both references. Rocq handles discharge, Require and Back. *)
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
