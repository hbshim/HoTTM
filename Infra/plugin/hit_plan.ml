(* Scope, substitution, arity and boundary checks shared by the elaborators. *)
open Hit_syntax
let fmt = Printf.sprintf
let fail msg = CErrors.user_err (Pp.str msg)
let words = String.concat " "
let par t = "(" ^ t ^ ")"
let call f = function [] -> f | xs -> par (words (f::xs))
let explicit f ps xs = if ps=[] && xs=[] then f else call ("@" ^ f) (ps @ xs)
let ids = List.map fst
let bind bs = words (List.map (fun (n,t) -> par (n ^ " : " ^ show t)) bs)
let pi bs t = if bs=[] then t else "forall " ^ bind bs ^ ", " ^ t
let lam bs t = if bs=[] then t else par ("fun " ^ bind bs ^ " => " ^ t)
let flat = List.concat_map (fun (ns,t) -> List.map (fun n -> n,t) ns)
let head = function Ref n -> n,[] | App (Ref n,args) -> n,args
  | t -> fail ("Expected a constructor application at " ^ show t)
let rec sub env = function
  | Ref n as t -> Option.default t (List.assoc_opt n env)
  | App (f,xs) -> app (sub env f) (List.map (sub env) xs)
  | Pi (ns,t,r) -> Pi(ns,sub env t,sub (List.filter (fun (n,_) -> not (List.mem n ns)) env) r)
  | Eq (x,y) -> Eq(sub env x,sub env y)
  | Concat (x,y) -> Concat(sub env x,sub env y)
  | Inverse x -> Inverse(sub env x)
let vars bs = List.map (fun (n,_) -> Ref n) bs
let reserved n =
  List.exists (fun prefix -> String.starts_with ~prefix n) ["hit__";"sf__"]
let valid n = if reserved n then fail ("Reserved generator name " ^ n)
let rec telescope ?(check=true) i = function
  | Pi (ns,t,r) ->
    if check then List.iter valid ns;
    let bs = if ns=[] then ["sf__arg" ^ string_of_int i] else ns in
    let rest,out = telescope ~check (i + List.length bs) r in
    flat [bs,t] @ rest,out
  | t -> [],t
type binders = (string * expr) list
type op = { n:string; bs:binders; ty:expr; dim:int }
type spec = { h:string; params:binders; ops:op list }
let at o = app (Ref o.n) (vars o.bs)
let pair = function Eq(l,r) -> l,r | _ -> fail "Expected parallel boundaries"
let find ops n = match List.find_opt (fun o -> o.n=n) ops with
  | Some o -> o | None -> fail ("Unknown or forward constructor " ^ n)
(* Same point constructor, externally supplied arguments. Let the Rocq
   elaborator check a reflexivity proof under the parameters and local binders.
   No auxiliary declaration is installed. The generated terms still go
   through ordinary Rocq elaboration and kernel checking. *)
let endpoints ctx left right =
  let converts l r =
    if l=r then true else
    try
      let goal = fmt "(refl %s : %s = %s)" (par (show l)) (par (show l)) (par (show r)) in
      let raw = Procq.parse_string (Procq.eoi_entry Procq.Constr.lconstr) (lam ctx goal) in
      let env = Global.env () in
      ignore (Constrintern.interp_constr env (Evd.from_env env) raw);
      true
    with exn when CErrors.noncritical exn -> false in
  left=right || (
    let a,x = head left and b,y = head right in
    a=b && List.length x=List.length y && List.for_all2 converts x y)

let rec boundary same ops = function
  | App (Ref "refl",[App (Ref "refl",_)]) ->
    fail "Nested reflexivity here would require a 3-cell. Expected an equality of edges."
  | App (Ref "refl",[x]) -> ignore (point ops x); x,x
  | Inverse w | App (Ref "HoTTM.Foundation.Equality.Eq.inv",[w]) ->
    let x,y = boundary same ops w in y,x
  | Concat (p,q) | App (Ref "HoTTM.Foundation.Equality.Eq.concat",[p;q]) ->
    let x,y = boundary same ops p and z,t = boundary same ops q in
    if not (same y z) then fail (fmt "Cannot compose %s with %s. Target %s differs from source %s."
      (show p) (show q) (show y) (show z)); x,t
  | t -> let n,args = head t in let o = find ops n in
    if o.dim<>1 then fail (n ^ " is not an edge. Expected a word of dimension one.");
    let env = instantiate o args in pair (sub env o.ty)
and instantiate o args =
  if List.length o.bs <> List.length args then fail ("Wrong number of arguments to " ^ o.n);
  List.combine (ids o.bs) args
and point ops t =
  let n,args = head t in let o = find ops n in
  if o.dim<>0 then fail ("Expected a point at " ^ show t);
  instantiate o args
let distinct ns = List.iter (fun n -> valid n;
  if List.length (List.filter ((=) n) ns)>1 then fail ("Duplicate name " ^ n)) ns
let analyse (h,ps,cs) =
  let params = flat ps in
  let fields = List.map (function Point(n,t) -> n,t | _ -> fail "Expected a field") cs in
  let names = h :: ids params @ ids fields in distinct names;
  let rec external_arg = function
    | Ref n -> if n=h || List.mem_assoc n fields then fail ("Expected external data at " ^ n)
    | App (f,xs) -> external_arg f; List.iter external_arg xs
    | Pi(_,x,y) | Eq(x,y) | Concat(x,y) -> external_arg x; external_arg y
    | Inverse x -> external_arg x in
  List.iter (fun (_,t) -> external_arg t) params;
  let step ops (n,t) =
    let bs,ty = telescope 0 t in
    List.iter (fun (x,a) -> external_arg a;
      if List.mem x names || List.length (List.filter ((=) x) (ids bs))>1 then fail ("Shadowed binder " ^ x)) bs;
    let dim = if ty=app (Ref h) (vars params) then 0 else
      let l,r = pair ty in
      let is_point e = match e with Ref a | App(Ref a,_) -> List.exists (fun o -> o.n=a && o.dim=0) ops | _ -> false in
      let previous = function
        | Ref a | App (Ref a,_) -> List.find_opt (fun o -> o.n=a && o.dim>=2) ops
        | _ -> None in
      match previous l,previous r with
      | Some a,Some b when a.dim=b.dim ->
        let instantiate_side t o=let _,xs=head t in sub (instantiate o xs) o.ty in
        if instantiate_side l a <> instantiate_side r b then fail ("Nonparallel higher boundaries at " ^ n);
        a.dim+1
      | Some _,_ | _,Some _ -> fail ("Expected named parallel boundaries of the same dimension at " ^ n)
      | _ -> if is_point l || is_point r then (ignore (point ops l); ignore (point ops r); 1)
      else (let same=endpoints (params @ bs) in
        let x,y = boundary same ops l and z,w = boundary same ops r in
        if not (same x z && same y w) then fail (fmt "%s has nonparallel boundaries %s → %s and %s → %s"
          n (show x) (show y) (show z) (show w)); 2) in
    if List.exists (fun o -> o.dim>dim) ops then fail ("Order points, edges and faces before " ^ n);
    ops @ [{n;bs;ty;dim}] in
  {h;params;ops=List.fold_left step [] fields}
let level s d = List.filter (fun o -> o.dim=d) s.ops

let rec occurs n = function
  | Ref x -> x=n
  | App (f,xs) -> occurs n f || List.exists (occurs n) xs
  | Pi (ns,t,u) -> occurs n t || (not (List.mem n ns) && occurs n u)
  | Eq (a,b) | Concat (a,b) -> occurs n a || occurs n b
  | Inverse p -> occurs n p

let require path =
  try ignore (Nametab.locate (Libnames.qualid_of_string path))
  with Not_found -> fail ("Import HoTTM.Mathematics.HigherCells for " ^ path ^ ".")

let support = "HoTTM.Mathematics.CellAttachment."
let names s = List.map (fun o -> o.n) s.ops
let public s =
  let rules mode =
    let p = s.h ^ "_" ^ mode in p :: List.map (fun n -> p ^ "_beta_" ^ n) (names s) in
  s.h :: names s @ rules "rec" @ rules "rect"
let scope s =
  let ns=s.h :: ids s.params @ names s in
  distinct ns;
  List.iter (fun o ->
    let rec check seen = function
      | [] -> ()
      | (x,_)::xs ->
        if List.mem x seen then fail ("Shadowed binder " ^ x ^ " in " ^ o.n);
        check (x::seen) xs in
    check ns o.bs) s.ops
let owner s commands =
  let owner=s.h ^ "_HIT" in
  ["Module " ^ owner; "Local Unset Implicit Arguments"] @ commands @
  ["End " ^ owner; fmt "Export %s (%s)" owner (String.concat ", " (public s))]
let define s n body = fmt "Definition %s %s := %s" n (bind s.params) body
let strict_point s mode o =
  let p=s.h ^ "_" ^ mode in
  let args="sf__P" :: List.map (fun c -> "sf__on_" ^ c.n) s.ops in
  let xs=ids o.bs in
  let args0=ids s.params in
  let ctor=explicit o.n args0 xs in
  fmt "Definition %s_beta_%s %s %s %s : %s %s = %s := refl _"
    p o.n (bind s.params) (words args) (words xs)
    (explicit p args0 args) ctor (call ("sf__on_" ^ o.n) xs)
