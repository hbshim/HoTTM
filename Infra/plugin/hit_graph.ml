(* Nonrecursive, nonindexed graphs. Translate the validated telescopes to
   the object and arrow labels of a free equality groupoid. The same plan
   is used for a declaration and a transactional preview. *)
open Hit_syntax
open Hit_plan

type mode = Dependent | Proposition | Constant

let eq name = "HoTTM.Foundation.Equality." ^ name
let dep name = "HoTTM.Foundation.DependentEquality." ^ name
let quiver name = "HoTTM.Foundation.Quiver.QuiverM." ^ name
let equality a b = call ("@" ^ eq "eq") ["_";a;b]
let method_name op = "hit__on_" ^ op.n
let label op = (if op.dim=0 then "hit__obj_" else "hit__arrow_") ^ op.n
let method_at op = call (method_name op) (ids op.bs)
let methods = List.map method_name

(* Check external arguments even in endpoint applications and nested
   products, before introducing names that could capture them. *)
let normalize (h, ps, ctors) =
  let params = flat ps in
  let carrier = app (Ref h) (vars params) in
  let field = function
    | Point (n,t) -> n,t,0
    | Path (n,t,a) ->
      if a<>carrier then fail ("Ambient annotation must name " ^ show carrier ^ " at " ^ n);
      n,t,1 in
  let fields = List.map field ctors in
  let blocked = h :: List.map (fun (n,_,_) -> n) fields in
  (* The indexed and recursive compilers call this command with their
     own sf__ names. Only hit__ is private to the graph compiler. *)
  let valid n =
    if String.starts_with ~prefix:"hit__" n then
      fail ("Reserved graph generator name " ^ n) in
  let distinct ns =
    let rec loop seen = function
      | [] -> ()
      | n::rest ->
        if List.mem n seen then fail ("Duplicate HIT name or shadowed binder: " ^ n);
        loop (n::seen) rest in
    loop [] ns in
  let names = blocked @ ids params in
  List.iter valid names; distinct names;
  let external_name n =
    valid n;
    if List.mem n blocked then fail ("Expected external data, found a HIT declaration: " ^ n) in
  let rec external_term = function
    | Ref n -> external_name n
    | App (f,args) -> external_term f; List.iter external_term args
    | Eq (a,b) -> external_term a; external_term b
    | Pi (ns,t,b) -> List.iter external_name ns; external_term t; external_term b
    | Inverse _ | Concat _ -> fail "Specify the equality scope on the path expression, e.g. (p⁻¹ · q)%_eq." in
  List.iter (fun (_,t) -> external_term t) params;
  let operation (n,t,dim) =
    let rec telescope i = function
      | Pi (ns,t,b) ->
        List.iter valid ns;
        let ns = if ns=[] then ["hit__arg" ^ string_of_int i] else ns in
        let rest,ty = telescope (i + List.length ns) b in
        flat [ns,t] @ rest,ty
      | ty -> [],ty in
    let bs,ty = telescope 0 t in
    distinct (names @ ids bs);
    List.iter (fun (_,a) -> external_term a) bs;
    if dim=0 && ty<>carrier then fail ("Expected a point returning " ^ show carrier);
    {n;bs;ty;dim} in
  let s = {h;params;ops=List.map operation fields} in
  let points = level s 0 in
  let endpoint t =
    let n, args = head t in
    let op = find points n in
    ignore (instantiate op args);
    List.iter external_term args in
  List.iter (fun op -> let l,r=pair op.ty in endpoint l; endpoint r) (level s 1);
  s

let translate ~qualified ~carrier_level signature =
  let instances n="@{" ^ words (List.init n (fun _ -> carrier_level)) ^ "}" in
  let s = normalize signature in
  let ps = s.params and points = level s 0 and edges = level s 1 in
  let applied f = explicit f (ids ps) in
  let carrier = applied s.h [] in
  let at op = applied op.n (ids op.bs) in
  let vertex prefix t =
    let n,args = head t in
    let args = List.map show args in
    if prefix="hit__on_" then call (prefix ^ n) args else applied (prefix ^ n) args in
  let on = vertex "hit__on_" in
  let over path a b = call (dep "Sig.lift") ["hit__P";path;a;b] in
  let def n binders ty body =
    let implicit (n,t) = fmt "{%s : %s}" n (show t) in
    words ["Definition";n;words (List.map implicit ps);binders;":";ty;":=";body] in
  let realization name args =
    let levels = if name="FreeEqualityGroupoid" then instances 3 else "" in
    call ("@HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid." ^ name ^ levels)
      (applied "hit__quiver" [] :: args) in
  (* Check the abstract algebra in the caller's environment. *)
  let intro_type op =
    let res = if op.dim=0 then s.h else
      let l,r=pair op.ty in call ("@" ^ eq "eq") [s.h;show l;show r] in
    fmt "(%s : %s)" op.n (pi op.bs res) in
  let algebra = words ["forall";bind ps;par (s.h ^ " : Type");
    words (List.map intro_type s.ops);",";s.h] in
  let labels name ops =
    let ctor op = words ["|"; label op; ":"; pi op.bs (applied name [])] in
    words ["Inductive"; name; bind ps; ": Type" ^ instances 1 ^ " :="; words (List.map ctor ops)] in
  let cases x ty ops body =
    let branch op = words (["|";"@" ^ label op] @ List.map (fun _ -> "_") ps @
                           ids op.bs @ ["=>";body op]) in
    words ["match";x;"as hit__i return";ty;"with";words (List.map branch ops);"end"] in
  let v = applied "hit__Obj" [] and e = applied "hit__Arrow" [] in
  let edge_var = "(hit__a : " ^ e ^ ")" in
  let incidence name side = def name edge_var v (cases "hit__a" v edges
    (fun op -> vertex "hit__obj_" (side (pair op.ty)))) in
  let graph = [
    labels "hit__Obj" points; labels "hit__Arrow" edges;
    incidence "hit__dom" fst; incidence "hit__cod" snd;
    def "hit__quiver" "" (quiver ("QuiverM" ^ instances 2))
      (call (quiver "make") [v;e;applied "hit__dom" [];applied "hit__cod" []]);
    words ["Definition";s.h;bind ps;":=";realization "FreeEqualityGroupoid" []]] in
  let introduction op =
    let label = applied (label op) (ids op.bs) in
    let ty,body = if op.dim=0 then carrier,realization "obj" [label]
      else let l,r=pair op.ty in equality (vertex "" l) (vertex "" r),realization "mor" [label] in
    def op.n (bind op.bs) ty body in
  let bind_methods mode ops =
    let motive = match mode with Constant -> "Type" | Dependent -> carrier ^ " -> Type"
      | Proposition -> carrier ^ " -> Prop" in
    let method_binder op =
      let ty = if op.dim=0 then
          (if mode=Constant then "hit__P" else call "hit__P" [at op])
        else let l,r=pair op.ty in
          if mode=Constant then equality (on l) (on r) else over (at op) (on l) (on r) in
      fmt "(%s : %s)" (method_name op) (pi op.bs ty) in
    words (par ("hit__P : " ^ motive) :: List.map method_binder ops) in
  let fiber x = call "hit__P" [realization "obj" [x]] in
  let vmethod = def "hit__obj_method"
    (words [bind_methods Dependent points; par ("hit__o : " ^ v)])
    (fiber "hit__o") (cases "hit__o" (fiber "hit__i") points method_at) in
  let vdata = "hit__P" :: methods points in
  let edge_type a =
    let image f = applied "hit__obj_method" (vdata @ [applied f [a]]) in
    over (realization "mor" [a]) (image "hit__dom") (image "hit__cod") in
  let emethod = def "hit__mor_method" (words [bind_methods Dependent s.ops;edge_var])
    (edge_type "hit__a") (cases "hit__a" (edge_type "hit__i") edges method_at) in
  let data = "hit__P" :: methods s.ops in
  let quiver_methods = ["hit__P"; applied "hit__obj_method" vdata; applied "hit__mor_method" data] in
  let transport op = call (eq "transportconst") [at op; on (fst (pair op.ty))] in
  let concat a b = call (eq "Eq.concat") [a;b] in
  let lift op = lam op.bs (concat (transport op) (method_at op)) in
  let rect_args = function
    | Constant -> par ("fun _ : " ^ carrier ^ " => hit__P") :: methods points @ List.map lift edges
    | _ -> data in
  let scheme mode =
    (if qualified then "" else s.h ^ "_") ^
    (match mode with Dependent -> "rect" | Proposition -> "ind" | Constant -> "rec") in
  let beta mode op = scheme mode ^ "_beta_" ^ op.n in
  let interface mode =
    let self = applied (scheme mode) data in
    let args = rect_args mode in
    let binders = bind_methods mode s.ops in
    let ty = if mode=Constant then carrier ^ " -> hit__P"
      else "forall hit__x : " ^ carrier ^ ", hit__P hit__x" in
    let body = if mode=Dependent then realization "FreeEqualityGroupoid_rect" quiver_methods
      else applied (scheme Dependent) args in
    let computation op =
      let chosen = method_at op and path = at op in
      let base () = applied (beta Dependent op) (args @ ids op.bs) in
      let lhs,proof = if op.dim=0 then call self [path],call (eq "refl") [chosen]
        else match mode with
        | Constant ->
          let lower = call (dep "lower_beta") [self;path] in
          let law = concat (call (eq "Eq.inv") [lower]) (base ()) in
          call (eq "ap") [self;path], call (eq "Eq.lcancel") [transport op;law]
        | Proposition -> call (dep "apd") [self;path],base ()
        | Dependent ->
          call (dep "apd@{hit__k hit__k hit__k}") [self;path],
          realization "FreeEqualityGroupoid_compt1" (quiver_methods @ [applied (label op) (ids op.bs)]) in
      let name = beta mode op ^ (if mode=Dependent && op.dim=1 then "@{hit__k +}" else "") in
      def name (words [binders;bind op.bs]) (equality lhs chosen) proof in
    def (scheme mode) binders ty body :: List.map computation s.ops,
    scheme mode :: List.map (beta mode) s.ops in
  let rules, exports = List.split (List.map interface [Dependent;Proposition;Constant]) in
  let public = s.h :: names s @ List.concat exports in
  let helpers = ["hit__Obj";"hit__Arrow";"hit__dom";"hit__cod";"hit__quiver";
                 "hit__obj_method";"hit__mor_method"] in
  algebra, graph @ List.map introduction s.ops @ [vmethod;emethod] @ List.concat rules,
  public, helpers @ List.map label s.ops @ public
