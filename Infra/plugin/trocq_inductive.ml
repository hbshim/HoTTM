(* Binary logical relations for uniform polynomial inductives. Each branch
   of the section is proved by induction on the actual supplied graph paths
   and their section laws. No proof irrelevance or decidable equality is used. *)
open Names
open Printf
open Hottm_ua.Trocq_class
module C = Hottm_predicates.Checked_constructor
let fail = Hottm_ua.Trocq_rules.reject
let words = String.concat " "
let app h args = "(" ^ words (h::args) ^ ")"
let bind x t = sprintf "(%s : %s)" x t
let var p i = p ^ string_of_int i
let triples i = [var "X" i;var "Y" i;var "R" i]
let eq x y = app "Equality.eq" [x;y]
let refl = "(Equality.refl _)"
let reverse b x y = if b then [y;x] else [x;y]
let pair b (x,y) = if b then y,x else x,y
let indices k = List.init k Fun.id

type field = Parameter of int | Recursive | Closed of string * string

(* A field at a previously derived closed type uses its own binary family.
   In particular, replacing the field comparison by equality would discard
   constructor witnesses and give the wrong reverse section. *)
let closed_field env t =
  match Constr.kind t with
  | Ind (ind,_) ->
    let head = GlobRef.IndRef ind in
    let path g = Libnames.string_of_path (Nametab.path_of_global g) in
    let open Trocq_registry in
    let lifts = List.filter_map (function
      | Lift (g,(Coherent,Coherent),r) when Environ.QGlobRef.equal env head g -> Some (path r)
      | _ -> None) !entries |> List.sort_uniq String.compare in
    begin match lifts with
    | [w] -> Closed (path head,w)
    | [] -> fail "Derive the closed field type before this constructor."
    | _ -> fail "The closed field type has several registered binary lifts."
    end
  | _ -> fail "Expected a type parameter, a derived closed field or a direct recursive occurrence."

let projection rev = function
  | "f" -> if rev then "comap" else "map"
  | "s" -> if rev then "comap_in_R" else "map_in_R"
  | "d" -> if rev then "R_in_comap" else "R_in_map"
  | _ -> if rev then "R_in_comapK" else "R_in_mapK"

let needed = function
  | "f" -> One | "s" -> Into | "d" -> Out | _ -> Coherent

type branch = {ctor:string; name:string; fields:field list}
type signature = {head:string; name:string; params:int list; branches:branch list;
                  template:bool}

let inspect name =
  let env = Global.env () in
  match Nametab.locate name with
  | GlobRef.IndRef ((mind,_) as ind) ->
    let mib,mip = Inductive.lookup_mind_specif env ind in
    let open Declarations in
    if mib.mind_ntypes <> 1 || mip.mind_nrealargs <> 0 ||
       mib.mind_finite = CoFinite || mib.mind_private <> None ||
       mib.mind_nparams_rec <> mib.mind_nparams then
      fail "Trocq Derive expects a public, nonindexed inductive with uniform parameters.";
    Option.iter (fun template ->
      if List.exists Option.is_empty template.template_param_arguments then
        fail "A mixed template has a rigid parameter. Supply its displayed relation explicitly.")
      mib.mind_template;
    let sigma,value = Evd.fresh_global env (Evd.from_env env) (GlobRef.IndRef ind) in
    let _,u = Constr.destInd (EConstr.to_constr sigma value) in
    let parameter p = match Context.Rel.Declaration.get_type p |> Constr.kind with
      | Sort (Sorts.Type _ | Sorts.Set) -> ()
      | _ -> fail "Each parameter must be a type." in
    List.iter parameter mib.mind_params_ctxt;
    let full id = ModPath.to_string (MutInd.modpath mind) ^ "." ^ Id.to_string id in
    let branch k id =
      let _,shape = C.constructor env mib mip k u in
      let field x =
        if Constr.equal x.C.ty shape.result then Recursive else
        match List.find_opt (fun i -> Constr.equal x.C.ty (Constr.mkVar (C.id (List.nth shape.params i)))) (indices (List.length shape.params)) with
        | Some i -> Parameter i
        | None -> closed_field env x.C.ty in
      {ctor=full id;name=Id.to_string id;fields=List.map field shape.fields} in
    {head=full mip.mind_typename;name=Id.to_string mip.mind_typename;
     params=indices mib.mind_nparams;template=Option.has_some mib.mind_template;
     branches=Array.to_list (Array.mapi branch mip.mind_consnames)}
  | _ -> fail "Trocq Derive requires an inductive type."

(* A supplied relation can have arbitrary constructor names. Check its
   shape here. The generated maps and section proofs then check the actual
   constructor endpoints and field relations, before any registry update. *)
let binary signature supplied =
  match supplied with
  | None -> signature.name ^ "_R", List.map (fun (b:branch) -> b.name ^ "_R") signature.branches
  | Some r ->
    let env = Global.env () in
    match Nametab.locate r with
    | GlobRef.IndRef ((mind,_) as ind) ->
      let mib,mip = Inductive.lookup_mind_specif env ind in
      let open Declarations in
      if mib.mind_ntypes <> 1 || mip.mind_nrealargs <> 2 ||
         mib.mind_nparams <> 3 * List.length signature.params ||
         Array.length mip.mind_consnames <> List.length signature.branches ||
         mib.mind_private <> None || mib.mind_finite = CoFinite then
        fail "Expected a public binary relation with one clause per source constructor.";
      let full id = ModPath.to_string (MutInd.modpath mind) ^ "." ^ Id.to_string id in
      full mip.mind_typename, List.map full (Array.to_list mip.mind_consnames)
    | _ -> fail "Expected an inductive binary relation."

let commands signature prefix ~generate (rel,constructors) =
  let out = ref [] in
  let emit fmt = ksprintf (fun s -> out := s :: !out) fmt in
  let {head;params;branches;template;_} = signature in
  let translated b = List.assoc b (List.combine branches constructors) in
  let source = List.map (var "X") params and target = List.map (var "Y") params in
  let carrier xs = app ("@" ^ head) xs in
  let args = List.concat_map triples params in
  let relation = app ("@" ^ rel) args in
  let raw i =
    let x = var "X" i and y = var "Y" i in
    [bind (x ^ " " ^ y) "Type"; bind (var "R" i) (x ^ " -> " ^ y ^ " -> Type")] in
  let typ xs = function Parameter i -> List.nth xs i | Recursive -> carrier xs | Closed (t,_) -> t in
  let rel_of = function Parameter i -> var "R" i | Recursive -> relation
    | Closed (t,w) -> app "@Param44.R" [t;t;w] in
  let ctor c xs vs = app ("@" ^ c.ctor) (xs @ vs) in
  let witness (c:branch) vs = app ("@" ^ translated c) (args @ vs) in
  let branch c =
    let js = indices (List.length c.fields) in
    let inputs j field =
      let x = var "a" j and y = var "b" j in
      words [bind x (typ source field);bind y (typ target field);
             bind (var "h" j) (app (rel_of field) [x;y])] in
    sprintf "| %s_R %s : %s" c.name (words (List.mapi inputs c.fields))
      (app relation [ctor c source (List.map (var "a") js);ctor c target (List.map (var "b") js)]) in
  (* A template parameter has no fixed global ceiling. Retain a separate
     level for each pair of carriers and a common witness level so that
     clients can supply the historical ordered instance explicitly. *)
  let universe i = var "carrier" i in
  let template_raw i =
    let x = var "X" i and y = var "Y" i in
    [bind (x ^ " " ^ y) ("Type@{" ^ universe i ^ "}");
     bind (var "R" i) (x ^ " -> " ^ y ^ " -> Type@{witness}")] in
  let levels = if template then "@{" ^ words (List.map universe params @ ["witness"]) ^ "}" else "" in
  if generate then emit "Inductive %s%s %s : %s -> %s -> Type := %s" rel levels
    (words (List.concat_map (if template then template_raw else raw) params)) (carrier source) (carrier target)
    (words (List.map branch branches));
  let dir rev = prefix ^ (if rev then "_back" else "_forth") in
  let props = function
    | Zero -> [] | One -> ["f"] | Into -> ["f";"s"] | Out -> ["f";"d"]
    | Both -> ["f";"s";"d"] | Coherent -> ["f";"s";"d";"k"] in
  let direction rev =
    let inputs,outputs = pair rev (source,target) in
    let input = carrier inputs and output = carrier outputs in
    let name tag = dir rev ^ "_" ^ tag in
    let r field x y = app (rel_of field) (reverse rev x y) in
    let operation kind i =
      let a = List.nth inputs i and b = List.nth outputs i in
      let f = var "f" i and s = var "s" i and d = var "d" i in
      let g = eq (app f ["a"]) "b" and t = r (Parameter i) "a" "b" in
      let forall = sprintf "forall (a : %s) (b : %s), " a b in
      let ty = match kind with
        | "f" -> a ^ " -> " ^ b
        | "s" -> forall ^ g ^ " -> " ^ t
        | "d" -> forall ^ t ^ " -> " ^ g
        | _ -> forall ^ "forall (w : " ^ t ^ "), " ^
          eq (app s ["a";"b";app d ["a";"b";"w"]]) "w" in
      bind (var kind i) ty in
    let binders c = words (List.concat_map (fun i ->
      raw i @ List.map (fun tag -> operation tag i) (props c)) params) in
    let invoke kind c = app ("@" ^ name kind) (List.concat_map (fun i ->
      triples i @ List.map (fun tag -> var tag i) (props c)) params) in
    let f = invoke "f" One and seed = invoke "seed" Into and s = invoke "s" Into
    and d = invoke "d" Out in
    let op kind field = match field with
      | Parameter i -> var kind i
      | Closed (t,w) -> app ("@Param44." ^ projection rev kind) [t;t;w]
      | Recursive ->
      (match kind with "f" -> f | "s" -> s | "d" -> d | _ -> assert false) in
    let define tag c index ty result make =
      let cases = List.map (fun br ->
        let js = indices (List.length br.fields) in
        let pattern = if index = "a" then
            ["@" ^ br.ctor] @ List.map (fun _ -> "_") params @ List.map (var "a") js
          else ["@" ^ translated br] @ List.map (fun _ -> "_") args @
            List.concat_map (fun i -> reverse rev (var "a" i) (var "b" i) @ [var "h" i]) js in
        "| " ^ words pattern ^ " => " ^ make br js) branches in
      let recurs = List.exists (fun b -> List.mem Recursive b.fields) branches in
      let body = if recurs then "fix rec__ " ^ ty ^ " {struct " ^ index ^ "}" else "fun " ^ ty ^ " => " in
      let ret = if recurs then " : " ^ result ^ " := " else "" in
      let scrutinee = if index="a" then "a as a" else
        words (["h as h in @" ^ rel] @ List.map (fun _ -> "_") args @ reverse rev "a" "b") in
      emit "Definition %s %s := %s%s match %s return %s with %s end"
        (name tag) (binders c) body ret scrutinee result (words cases) in
    let x = var "a" and y = var "b" and h = var "h" in
    let mapped br j = app (op "f" (List.nth br.fields j)) [x j] in
    define "f" One "a" (bind "a" input) output (fun br _ ->
      ctor br outputs (List.mapi (fun j field ->
        app (if field=Recursive then "rec__" else op "f" field) [x j]) br.fields));
    define "seed" Into "a" (bind "a" input) (r Recursive "a" (app f ["a"])) (fun br js ->
      witness br (List.concat_map (fun j ->
        let field = List.nth br.fields j in
        let w = if field=Recursive then app "rec__" [x j]
          else app (op "s" field) [x j;mapped br j;refl] in
        reverse rev (x j) (mapped br j) @ [w]) js));
    let ab = bind "a" input ^ " " ^ bind "b" output in
    emit "Definition %s %s %s (p : %s) : %s := Equality.transport (fun z => %s) p (%s a)"
      (name "s") (binders Into) ab (eq (app f ["a"]) "b") (r Recursive "a" "b") (r Recursive "a" "z") seed;
    let related = ab ^ " " ^ bind "h" (r Recursive "a" "b") in
    let congruence br js y path =
      let step i =
        let arg j = if j<i then y j else if j=i then "z" else mapped br j in
        app "Equality.ap" ["(fun z => " ^ ctor br outputs (List.map arg js) ^ ")";path i] in
      match List.map step js with
      | [] -> refl | hd::tl -> List.fold_left (fun a b -> app "Equality.Eq.concat" [a;b]) hd tl in
    define "d" Out "h" related (eq (app f ["a"]) "b") (fun br js ->
      congruence br js y (fun j ->
        let field = List.nth br.fields j in
        app (if field=Recursive then "rec__" else op "d" field) [x j;y j;h j]));
    let helper (br:branch) = name ("section_" ^ br.name) in
    List.iter (fun br ->
      let js = indices (List.length br.fields) in
      let field j = List.nth br.fields j and p = var "p" and k = var "k" in
      let data j = words [bind (x j) (typ inputs (field j)); bind (y j) (typ outputs (field j));
        bind (h j) (r (field j) (x j) (y j)); bind (p j) (eq (mapped br j) (y j));
        bind (k j) (eq (app (op "s" (field j)) [x j;y j;p j]) (h j))] in
      let goal y h p =
        let clause = app s [ctor br inputs (List.map x js);ctor br outputs (List.map y js);
                            congruence br js y p] in
        let w = witness br (List.concat_map (fun j -> reverse rev (x j) (y j) @ [h j]) js) in
        eq clause w in
      (* Keep the source fixed while varying the target, then vary the
         witness over that target. The two base cases reduce on open data. *)
      let rec method_term y h p = function
        | [] -> refl
        | j::rest ->
          let replace f value i = if i=j then value else f i in
          let base = mapped br j in
          let at_base = app (op "s" (field j)) [x j;base;refl] in
          let y' = replace y base and p' = replace p refl in
          let motive = sprintf "(fun %s %s => forall %s %s, %s)" (y j) (p j)
            (bind (h j) (r (field j) (x j) (y j)))
            (bind (k j) (eq (app (op "s" (field j)) [x j;y j;p j]) (h j))) (goal y h p) in
          let fiber = sprintf "(fun %s %s => %s)" (h j) (k j) (goal y' h p') in
          let sub = method_term y' (replace h at_base) p' rest in
          app "Equality.eq_dom_rect" [base;motive;
            app "Equality.eq_dom_rect" [at_base;fiber;sub];y j;p j;h j;k j] in
      emit "Definition %s %s %s : %s := %s"
        (helper br) (binders Into) (words (List.map data js)) (goal y h p) (method_term y h p js)) branches;
    define "k" Coherent "h" related (eq (app s ["a";"b";app d ["a";"b";"h"]]) "h") (fun br js ->
      let data j =
        let arg = [x j;y j;h j] and field = List.nth br.fields j in
        arg @ [app (op "d" field) arg;
               app (if field=Recursive then "rec__" else op "k" field) arg] in
      app ("@" ^ helper br) (List.concat_map (fun i -> triples i @ [var "f" i;var "s" i]) params @
                              List.concat_map data js)) in
  direction false; direction true;
  List.iter (fun ((m,n) as c) ->
    let cls = param c in
    let binders i = let a = var "X" i and b = var "Y" i in
      words [bind (a ^ " " ^ b) "Type";bind (var "u" i) (app (cls ^ ".Rel") [a;b])] in
    let project i field = app (cls ^ "." ^ field) [var "X" i;var "Y" i;var "u" i] in
    let raw i = [var "X" i;var "Y" i;project i "R"] in
    let relation = app ("@" ^ rel) (List.concat_map raw params) in
    let package rev level =
      let project_op op =
        app ("@" ^ dir rev ^ "_" ^ op) (List.concat_map (fun i ->
          raw i @ List.map (fun k -> project i (projection rev k)) (props (needed op))) params) in
      let r = if rev then app "sym_rel" [relation] else relation in
      app ("@Map" ^ string level ^ ".BuildHas")
        (reverse rev (carrier source) (carrier target) @ [r] @ List.map project_op (props level)) in
    (* The relation record is invariant. If Rocq minimizes the result
       level to that of the input, even list_rel00 loses clients that
       lift into a higher universe. Only fix the output instance here. *)
    emit "Definition %s_rel%s@{lift +} %s := @%s.BuildRel@{lift} %s %s %s %s %s"
      prefix (suffix c) (words (List.map binders params)) cls (carrier source) (carrier target)
      relation (package false m) (package true n)) all;
  (* The one-sided family is also a public interface. Keep the original
     map strength of each parameter, including the incomparable middle
     classes. The projections use exactly the operations they require. *)
  List.iter (fun level ->
    let tag = string level in
    let cls = "Map" ^ tag in
    let packed i = triples i @ [var "u" i] in
    let binders = words (List.concat_map (fun i -> raw i @
      [bind (var "u" i) (app ("@" ^ cls ^ ".Has") (triples i))]) params) in
    let operation op = app ("@" ^ dir false ^ "_" ^ op) (List.concat_map (fun i ->
      triples i @ List.map (fun k -> app ("@" ^ cls ^ "." ^ projection false k) (packed i))
        (props (needed op))) params) in
    let map_name = prefix ^ "_map" ^ tag in
    emit "Definition %s %s := @%s.BuildHas %s %s %s %s" map_name binders cls
      (carrier source) (carrier target) relation (words (List.map operation (props level)));
    if level=Coherent then
      List.iter (fun (suffix,op) ->
        emit "Definition %s_%s %s := %s" prefix suffix binders (operation op))
        ["mR","s";"Rm","d";"mRRmK","k"]) Hottm_ua.Trocq_class.levels;
  List.rev !out

(* The supplementary derivations are opt-in. A constructor projection
   takes defaults for the other branches. Applying it to the generating
   equality recovers the specified component path by path induction. *)
let injections signature prefix =
  let {head;params;branches;_} = signature in
  let out = ref [] in
  let emit fmt = ksprintf (fun s -> out := s :: !out) fmt in
  let xs = List.map (var "X") params in
  let parameters = words (List.map (fun x -> bind x "Type") xs) in
  let wild = List.map (fun _ -> "_") xs in
  let carrier = app ("@" ^ head) xs in
  let ty = function Recursive -> carrier | Parameter i -> List.nth xs i | Closed (t,_) -> t in
  let x = var "x" and y = var "y" and p = var "p" in
  List.iteri (fun k (br:branch) ->
    let js = indices (List.length br.fields) in
    let ctor f = app ("@" ^ br.ctor) (xs @ List.map f js) in
    let field j = ty (List.nth br.fields j) in
    let defaults = List.map (fun j -> bind (x j) (field j)) js in
    let pairs proof = words (List.concat_map (fun j ->
      [bind (x j ^ " " ^ y j) (field j)] @
      if proof then [bind (p j) (eq (x j) (y j))] else []) js) in
    List.iter (fun i ->
      let proj = sprintf "proj%s%d" br.name (i+1) in
      let index = sprintf "%d%d" (k+1) (i+1) in
      let inj = prefix ^ "_injections" ^ index in
      let case (b:branch) =
        let same = b.ctor = br.ctor in
        let vs = List.mapi (fun j _ -> if same && j=i then "selected" else "_") b.fields in
        "| " ^ words (("@" ^ b.ctor)::wild @ vs) ^ " => " ^ (if same then "selected" else x i) in
      emit "Definition %s %s %s (v : %s) : %s := match v with %s end"
        proj parameters (words defaults) carrier (field i) (words (List.map case branches));
      let get = app ("@" ^ proj) (xs @ List.map x js) in
      emit "Definition %s %s %s (e : %s) := Equality.ap %s e"
        inj parameters (pairs false) (eq (ctor x) (ctor y)) get;
      let goal y p =
        let step j tail =
          let value r = if r<j then y r else if r=j then "z" else x r in
          let path = app "Equality.ap" ["(fun z => " ^ ctor value ^ ")";p j] in
          app "Equality.Eq.concat" [path;tail] in
        let path = List.fold_right step js ("(Equality.refl " ^ ctor y ^ ")") in
        eq (app ("@" ^ inj) (xs @ List.concat_map (fun j -> [x j;y j]) js @ [path])) (p i) in
      let rec prove y p = function
        | [] -> refl
        | j::rest ->
          let set f z r = if r=j then z else f r in
          let motive = "(fun v q => " ^ goal (set y "v") (set p "q") ^ ")" in
          app "Equality.eq_dom_rect" [x j;motive;prove (set y (x j)) (set p refl) rest;y j;p j] in
      emit "Definition %s_injK%s %s %s : %s := %s" prefix index parameters (pairs true)
        (goal y p) (prove y p js)) js) branches;
  List.rev !out

(* Reverse the actual binary constructor witness, including the recursive
   witnesses. The second application is compared to the original proof
   by congruence in each field. No uniqueness of witnesses is used. *)
let symmetry signature prefix (rel,constructors) =
  let {head;params;branches;_} = signature in
  let x = var "x" and y = var "y" and h = var "h" in
  let a = var "X" and b = var "Y" and r = var "R" in
  let parameters = words (List.concat_map (fun i ->
    [bind (a i ^ " " ^ b i) "Type";bind (r i) (a i ^ " -> " ^ b i ^ " -> Type")]) params) in
  let xs = List.concat_map triples params in
  let ys = List.concat_map (fun i -> [b i;a i;"(fun v u => " ^ app (r i) ["u";"v"] ^ ")"]) params in
  let endpoints = bind "a" (app ("@" ^ head) (List.map a params)) ^ " " ^
                  bind "b" (app ("@" ^ head) (List.map b params)) in
  let domain = app ("@" ^ rel) (xs @ ["a";"b"]) in
  let codomain = app ("@" ^ rel) (ys @ ["b";"a"]) in
  let sym = app ("@" ^ prefix ^ "_sym") (xs @ ["a";"b"]) in
  let inv = app ("@" ^ prefix ^ "_sym") (ys @ ["b";"a"]) in
  let law = eq (app inv [app sym ["w"]]) "w" in
  let recurs = List.exists (fun b -> List.mem Recursive b.fields) branches in
  let body proving br c =
    let js = indices (List.length br.fields) in
    let field j = List.nth br.fields j in
    let args f = List.concat_map (fun j -> [x j;y j;f j]) js in
    let translated rev f = app ("@" ^ c)
      (if rev then ys @ List.concat_map (fun j -> [y j;x j;f j]) js else xs @ args f) in
    let pattern = words (("@" ^ c)::List.map (fun _ -> "_") xs @ args h) in
    let closed w suffix =
      let tag = "_rel44" in
      if not (String.ends_with ~suffix:tag w) then fail "Expected a derived closed-field lift.";
      "@" ^ String.sub w 0 (String.length w - String.length tag) ^ suffix in
    let reverse j = match field j with
      | Parameter _ -> h j
      | Recursive -> app "go__" [x j;y j;h j]
      | Closed (_,w) -> app (closed w "_sym") [x j;y j;h j] in
    let twice j = match field j with
      | Parameter _ -> h j
      | Recursive -> app ("@" ^ prefix ^ "_sym")
          (ys @ [y j;x j;app ("@" ^ prefix ^ "_sym") (xs @ [x j;y j;h j])])
      | Closed (_,w) -> app (closed w "_sym") [y j;x j;reverse j] in
    let proof j = match field j with
      | Parameter _ -> None
      | Recursive -> Some (app "go__" [x j;y j;h j])
      | Closed (_,w) -> Some (app (closed w "_symK") [x j;y j;h j]) in
    let step j = Option.map (fun path ->
      let v i = if i<j then h i else if i=j then "z" else twice i in
      app "Equality.ap" ["(fun z => " ^ translated false v ^ ")";path]) (proof j) in
    let method_ = if not proving then translated true reverse else
      match List.filter_map step js with
      | [] -> refl
      | first::rest -> List.fold_left (fun u v -> app "Equality.Eq.concat" [u;v]) first rest in
    "| " ^ pattern ^ " => " ^ method_ in
  let define proving tag result =
    let args = endpoints ^ " " ^ bind "w" domain in
    let fn = if recurs then "fix go__ " ^ args ^ " {struct w} : " ^ result ^ " :="
             else "fun " ^ args ^ " =>" in
    let scrutinee = words (("@" ^ rel)::List.map (fun _ -> "_") xs @ ["a";"b"]) in
    sprintf "Definition %s_%s %s := %s match w as w in %s return %s with %s end"
      prefix tag parameters fn scrutinee result (words (List.map2 (body proving) branches constructors)) in
  let counit = app ("@" ^ prefix ^ "_symK") (ys @ ["b";"a"]) in
  [define false "sym" codomain; define true "symK" law;
   sprintf "Definition %s_rsymK %s %s := BasicTypes.Sig.exists PointwiseEquality.RightInverse.RightInverse %s (PointwiseEquality.RightInverse.Build_RightInverse _ _ _ %s %s)"
     prefix parameters endpoints sym inv counit]

let derive ?(mode=`Relation) ?using reference prefix =
  let open Vernactypes in
  typed_vernac { ignore_state with proof = Proof.Reject; prog = Prog.Read } (fun st ->
    let signature = inspect reference in
    let prefix = Option.cata Id.to_string signature.name prefix in
    let state = { prog = NeList.singleton st.prog; proof = None; opaque_access = () } in
    let execute state source =
      try
        let raw = Procq.parse_string (Procq.eoi_entry Pvernac.Vernac_.vernac_control) (source ^ ".") in
        let v = (Synterp.synterp_control ~intern:Vernacinterp.fs_intern raw).CAst.v in
        fst (Vernactypes.run (Vernacentries.translate_vernac ~loc:(Loc.initial Loc.ToplevelInput)
          ~atts:v.attrs v.expr) state)
      with e when CErrors.noncritical e ->
        CErrors.user_err Pp.(str source ++ fnl () ++ CErrors.print e) in
    let ((rel,rel_ctors) as data) = binary signature using in
    let run lines = ignore (List.fold_left execute state lines) in
    begin match mode with
    | `Injections -> run (injections signature prefix)
    | `Symmetry ->
      if not (Trocq_registry.already_derived reference prefix rel) then
        fail "Derive the binary relation before its symmetry.";
      run (symmetry signature prefix data)
    | `Relation when Trocq_registry.already_derived reference prefix rel -> ()
    | `Relation ->
      run (commands signature prefix ~generate:(Option.is_empty using) data);
      Trocq_registry.derived reference rel
        (List.map2 (fun b r -> b.ctor,r) signature.branches rel_ctors) prefix
    end;
    no_state)
