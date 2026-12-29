(* The index map and the two incidence maps are read from the constructor
   applications. The transport label remains part of the checked boundary,
   even for an endomorphism of an index. *)
open Hit_syntax
open Hit_plan

let panel index s =
  let unsupported msg=fail (s.h ^ ": " ^ msg) in
  let carrier=app (Ref s.h) (vars s.params) in
  match s.ops with
  | [v;e;w] ->
    let vertex,vertices,idx=match v.bs,head v.ty with
      | [x,t],(h,args) when h=s.h && List.length args=List.length s.params+1 &&
          CList.firstn (List.length s.params) args=vars s.params -> x,t,List.hd (List.rev args)
      | _ -> unsupported "Expected a vertex family with one label and one result index." in
    let point t=match head t with
      | n,[x] when n=v.n -> x
      | _ -> unsupported ("Expected " ^ v.n ^ " applied to one vertex label.") in
    let i,inc,k,lanes=match e.bs with
      | [i,t;k,u] -> i,t,k,u
      | _ -> unsupported ("Expected incidence and lane binders on " ^ e.n) in
    let src,dst,label=match pair e.ty with
      | App(Ref "transport",[c;r;x]),y when c=carrier -> point x,point y,r
      | x,y -> let a=point x in a,point y,app (Ref "refl") [sub [vertex,a] idx] in
    List.iter (fun t -> if occurs k t then unsupported
      ("A lane cannot change the incidence or transport label at " ^ e.n)) [src;dst;label];
    let j,_,faces=match w.bs with
      | [j,t;m,u] when t=inc -> j,m,u
      | _ -> unsupported ("Expected incidence and face binders on " ^ w.n) in
    let side x=match head x with
      | n,[Ref a;k] when n=e.n && a=j -> k
      | _ -> unsupported ("The face " ^ w.n ^
          " needs two lanes of the same incidence. Comparing base routes requires an explicit boundary comparison.") in
    let l,r=pair w.ty in
    let at name ty t=lam [name,ty] (show t) in
    let args=[show index;show vertices;show inc;at i inc lanes;at j inc faces;
      lam w.bs (show (side l));lam w.bs (show (side r));at vertex vertices idx;
      at i inc src;at i inc dst;at i inc label] in
    let ref n=support ^ "Indexed." ^ n in
    require (ref "panel_rect");
    let alias n k=define s n (explicit (ref k) args []) in
    let methods mode scheme line film =
      let p=s.h ^ "_" ^ mode in
      let pt=fmt "Definition %s_beta_%s %s sf__P sf__b sf__d sf__w %s : %s %s %s = sf__b %s := refl _"
        p v.n (bind s.params) (bind v.bs)
        (explicit p (ids s.params) ["sf__P";"sf__b";"sf__d";"sf__w"]) (show idx)
        (explicit v.n (ids s.params) [vertex]) vertex in
      [alias p scheme;pt;alias (p ^ "_beta_" ^ e.n) line;alias (p ^ "_beta_" ^ w.n) film] in
    owner s ([alias s.h "G";alias v.n "vertex";alias e.n "edge";alias w.n "panel";
      alias (e.n ^ "_lift") "Raw"] @
      methods "rect" "panel_rect" "beta_lane" "beta_panel" @ methods "rec" "panel_rec" "rec_lane" "rec_panel")
  | _ -> unsupported "Expected a vertex family, labelled lanes and same-incidence faces."

(* Point-only families use Rocq's polynomial induction rule. Retain every
   recursive input, its own index and its induction hypothesis in order. *)
let polynomial index s =
  let ps=ids s.params and params=bind s.params in
  let data n=explicit ("sf__Data." ^ n) ps [] in
  let sort=match index with None -> "Type" | Some i -> show i ^ " → Type" in
  let indices t=match head t with
    | h,args when h=s.h && List.length args=List.length ps + (if index=None then 0 else 1)
        && CList.firstn (List.length ps) args=vars s.params ->
      List.map show (CList.skipn (List.length ps) args)
    | _ -> fail ("Expected " ^ s.h ^ " with its parameters and result indices at " ^ show t) in
  let constructor o=
    ignore(indices o.ty);
    o.n ^ " : " ^ pi o.bs (show o.ty) in
  let method_name o="sf__on_" ^ o.n in
  let methods=List.map method_name s.ops in
  let motive=if index=None then "(fun _ => sf__P)" else "(fun _ _ => sf__P)" in
  let scheme mode=
    let p=s.h ^ "_" ^ mode in
    let build=if mode="rect" then define s p (data (s.h ^ "_rect")) else
      fmt "Definition %s %s (sf__P : Type) := %s" p params
        (call (data (s.h ^ "_rect")) [motive]) in
    let use=explicit p ps ("sf__P"::methods) in
    let law o =
      let argument (x,t)=
        if not (occurs s.h t) then [x] else
        let bs,ty=telescope (List.length o.bs) t in
        if List.exists (fun (_,u) -> occurs s.h u) bs then
          fail ("Negative occurrence of " ^ s.h ^ " in " ^ o.n);
        [x;lam bs (call use (indices ty @ [call x (ids bs)]))] in
      let lhs=call use (indices o.ty @ [explicit o.n ps (ids o.bs)]) in
      let rhs=call (method_name o) (List.concat_map argument o.bs) in
      fmt "Definition %s_beta_%s %s sf__P %s %s : %s = %s := refl _"
        p o.n params (words methods) (bind o.bs) lhs rhs in
    build :: List.map law s.ops in
  owner s (["Module sf__Data";"Local Set Elimination Schemes";
    fmt "Inductive %s %s : %s := %s%s" s.h params sort (if s.ops=[] then "" else "| ")
      (String.concat " | " (List.map constructor s.ops));"End sf__Data"] @
    List.map (fun n -> define s n (data n)) (s.h::names s) @ scheme "rect" @ scheme "rec")

(* Fibrewise recursive loops. The label type may itself depend on the
   index. The recursive hypothesis is at the very input of the loop. *)
let loops index s =
  match s.ops with
  | [b;p] when b.dim=0 && p.dim=1 ->
    let bad ()=fail ("Expected a based recursive loop within each fibre of " ^ s.h) in
    let family i=app (Ref s.h) (vars s.params @ [Ref i]) in
    (match b.bs,p.bs with
     | [v,t],(i,u)::rest when t=index && u=index && b.ty=family v &&
         p.ty=Eq(app (Ref b.n) [Ref i], app (Ref b.n) [Ref i]) ->
       let labels=match rest with
         | [_,a;_,x] when x=family i && not (occurs s.h a) -> show a
         | _ -> bad () in
       let ref n=support ^ "Descent." ^ n in
       require (ref "beta_turn");
       let at n=explicit (ref n) [labels] [] in
       let carrier=call s.h [i] in
       let scheme dep =
         let pref=s.h ^ (if dep then "_rect" else "_rec") in
         let motive=if dep then pi [i,index] (carrier ^ " → Type") else "Type" in
         let value x=if dep then call "sf__P" [i;x] else "sf__P" in
         let point=call b.n [i] and a=call "sf__b" [i] in
         let target=if dep then call "Sig.lift" [call "sf__P" [i];call p.n [i;"sf__l";"sf__x"];a;a]
           else a ^ " = " ^ a in
         let method_ty=pi [i,index] (fmt "forall (sf__l : %s) (sf__x : %s), %s → %s"
           labels carrier (value "sf__x") target) in
         let args=[(if dep then call "sf__P" [i] else "sf__P");a;call "sf__d" [i]] in
         let ctx=fmt "(sf__P : %s) (sf__b : %s) (sf__d : %s) %s"
           motive (pi [i,index] (value point)) method_ty (bind [i,index]) in
         [fmt "Definition %s %s := %s" pref ctx (call (at (if dep then "section" else "run")) args);
          fmt "Definition %s_beta_%s %s : %s sf__P sf__b sf__d %s %s = %s := refl _"
            pref b.n ctx pref i point a;
          fmt "Definition %s_beta_%s %s := %s" pref p.n ctx
            (call (at (if dep then "beta_turn" else "beta_run")) args)] in
       let alias n k=fmt "Definition %s %s := %s" n (bind [i,index]) (at k) in
       let context=if s.params=[] then [] else ["Context " ^ bind s.params] in
       owner s (["Section sf__Parameters"] @ context @
         [alias s.h "C";alias b.n "b";alias p.n "turn"] @ scheme true @ scheme false @
         ["End sf__Parameters"])
     | _ -> bad ())
  | _ -> fail ("Expected indexed recursive points or a recursive loop at " ^ s.h)

(* A family of positive recursive loops. Compile the external telescopes
   as constructors of the label type. Pattern elimination on labels computes
   both the child's index and the choice of method at that index. *)
let mixed index s =
  let ps=ids s.params and params=bind s.params in
  let i="sf__i" and l="sf__l" and x="sf__x" in
  let idx=[i,index] in
  let family t=app (Ref s.h) (vars s.params @ [t]) in
  let b,rest=match s.ops with
    | ({bs=[v,t];ty;_} as b)::rest when t=index && ty=family (Ref v) -> b,rest
    | _ -> fail ("Expected a point in every fiber of " ^ s.h) in
  let external_data t=not (List.exists (fun n -> occurs n t) (s.h :: names s)) in
  let parse o =
    let error msg=fail (s.h ^ "." ^ o.n ^ ": " ^ msg) in
    match o.bs with
    | (v,t)::xs when t=index && xs<>[] ->
      let point=app (Ref b.n) [Ref v] in
      if o.ty<>Eq(point,point) then error "Expected a loop at the point of the output fiber.";
      let args=List.rev (List.tl (List.rev xs)) in
      let child=snd (List.hd (List.rev xs)) in
      let j=match child with
        | App (Ref h,ts) when h=s.h && ts<>[] ->
          let j=List.hd (List.rev ts) in
          if child<>family j || not (external_data j) then error "Invalid recursive parameters or index.";
          j
        | _ -> error "Expected a direct positive recursive argument as the last input." in
      if not (List.for_all (fun (_,a) -> external_data a) args) then
        error "A recursive occurrence in a label type is not positive data in this signature.";
      let rename=sub [v,Ref i] in
      o,List.map (fun (n,a) -> n,rename a) args,show (rename j)
    | _ -> error "Expected an index, external labels and one recursive input." in
  let branches=List.map parse rest in
  let tag o="sf__tag_" ^ o.n in
  let inj o args=explicit (tag o) ps (i::ids args) in
  let labels=explicit "sf__Labels" ps [] in
  let constructor (o,args,_)=tag o ^ " : " ^ pi args (call "sf__Labels" (ps @ [i])) in
  let data=fmt "Inductive sf__Labels %s %s : Type := | %s" params (bind idx)
    (String.concat " | " (List.map constructor branches)) in
  let cases motive f=explicit "sf__Labels_rect" ps (i::motive::List.map f branches) in
  let next=fmt "Definition sf__next %s %s := %s" params (bind idx)
    (cases ("(fun _ => " ^ show index ^ ")") (fun (_,args,j) -> lam args j)) in
  let ref k=support ^ "Mixed." ^ k in
  require (ref "beta_turn");
  let at k=explicit (ref k) [show index;labels;explicit "sf__next" ps []] [] in
  let ctor (o,args,_)=fmt "Definition %s %s %s := %s" o.n params (bind (idx @ args))
    (call (at "turn") [i;inj o args]) in
  let scheme dep =
    let p=s.h ^ (if dep then "_rect" else "_rec") in
    let carrier j=explicit s.h ps [j] in
    let value j a=if dep then call "sf__P" [j;a] else "sf__P" in
    let point=explicit b.n ps [i] and u=call "sf__b" [i] in
    let motive=if dep then pi idx (carrier i ^ " → Type") else "Type" in
    let method_type j path=fmt "forall (%s : %s), %s → %s" x (carrier j) (value j x)
      (if dep then call "Sig.lift" [call "sf__P" [i];path;u;u] else u ^ " = " ^ u) in
    let name o="sf__on_" ^ o.n in
    let clause (o,args,j)=par (name o ^ " : " ^ pi (idx @ args)
      (method_type j (explicit o.n ps (i::ids args @ [x])))) in
    let ctx=fmt "%s (sf__P : %s) (sf__b : %s) %s" params motive
      (pi idx (value i point)) (words (List.map clause branches)) in
    let dispatch=lam idx (cases (fmt "(fun %s => %s)" l
      (method_type (explicit "sf__next" ps [i;l]) (call (at "turn") [i;l;x])))
      (fun (o,args,_) -> lam args (call (name o) (i::ids args)))) in
    let use k xs=call (at k) ("sf__P"::"sf__b"::dispatch::xs) in
    let fn=explicit p ps ("sf__P"::"sf__b"::List.map name rest) in
    let law (o,args,j)=
      let xs=i::ids args @ [x] in
      let lhs=call (if dep then "apd" else "ap") [call fn [i];explicit o.n ps xs] in
      let rhs=call (name o) (xs @ [call fn [j;x]]) in
      fmt "Definition %s_beta_%s %s %s (%s : %s) : %s = %s := %s" p o.n ctx
        (bind (idx @ args)) x (carrier j) lhs rhs
        (use (if dep then "beta_turn" else "beta_run") [i;inj o args;x]) in
    [fmt "Definition %s %s := %s" p ctx (use (if dep then "section" else "run") []);
     fmt "Definition %s_beta_%s %s %s : %s = %s := refl _" p b.n ctx (bind idx)
       (call fn [i;point]) u] @ List.map law branches in
  owner s (["Local Set Elimination Schemes";data;next;define s s.h (at "C");define s b.n (at "b")]
    @ List.map ctor branches @ scheme true @ scheme false)

let recursive index s =
  (* Keep the existing fiberwise specialization and its universe signature. *)
  match s.ops with
  | [_;{bs=[i,_;_,_;_,child];_}] when child=app (Ref s.h) (vars s.params @ [Ref i]) ->
    loops index s
  | _ -> mixed index s

(* The left hand side of a face must exhibit the change of base path.
   Use the equality as supplied. At no point identify two paths merely
   because their endpoints are convertible. *)
let routes index s v p q w =
  let bad o msg=fail (s.h ^ "." ^ o.n ^ ": " ^ msg) in
  let single o=match o.bs with [x,t] -> x,t | _ -> bad o "Expected a single label." in
  let carrier=app (Ref s.h) (vars s.params) in
  let vertex,vertices=single v and k,lanes=single p and k',lanes'=single q
  and m,faces=single w in
  let idx=match head v.ty with
    | h,args when h=s.h && args<>[] && List.rev (List.tl (List.rev args))=vars s.params ->
      List.hd (List.rev args)
    | _ -> bad v "Expected the family at the vertex index." in
  let external_data o t=
    if List.exists (fun n -> occurs n t) (s.h::names s) then bad o "Expected external label data." in
  List.iter (fun o -> external_data o (snd (single o))) [v;p;q;w];
  external_data v idx;
  let incidence o x=match pair o.ty with
    | App (Ref "transport",[c;t;App(Ref a,[src])]),App(Ref b,[dst])
      when c=carrier && a=v.n && b=v.n ->
      List.iter (fun g ->
        external_data o g;
        if occurs x g then bad o "An endpoint or its base path depends on the lane.") [src;dst;t];
      src,dst,t
    | _ -> bad o "Expected transport along a base path between two vertices." in
  let a,b,r=incidence p k and a',b',t=incidence q k' in
  if a<>a' || b<>b' || lanes<>lanes' then
    bad q "The lanes must have the same two vertices and the same label type.";
  let point x=app (Ref v.n) [x] in
  let family=app (Ref "edge_over") [carrier;point a;point b] in
  let e,lo,hi=match pair w.ty with
    | App (Ref "transport",[f;e;App(Ref l,[lo])]),App(Ref u,[hi])
      when f=family && l=p.n && u=q.n ->
      List.iter (external_data w) [e;lo;hi];
      if occurs m e then bad w "Supply a fixed comparison of the two base paths.";
      e,lo,hi
    | _ -> bad w ("Expected transport " ^ show family ^ " along a base equality between the two lanes.") in
  let args=[show index;show vertices;show lanes;show faces;lam w.bs (show lo);lam w.bs (show hi);
            lam v.bs (show idx);show a;show b;show r] in
  let cmp=[show t;show e] in
  let ref n=support ^ "Routes." ^ n in
  require (ref "beta_film");
  let alias n k xs=define s n (explicit (ref k) args xs) in
  let methods dep =
    let pref=s.h ^ (if dep then "_rect" else "_rec") in
    let inputs=["sf__P";"sf__u";"sf__p";"sf__q";"sf__w"] in
    let law n k tail =
      let passed=if dep then CList.firstn 3 inputs @ cmp @ CList.skipn 3 inputs else inputs @ tail in
      fmt "Definition %s %s %s := %s" n (bind s.params) (words inputs) (explicit (ref k) args passed) in
    let beta o k tail=law (pref ^ "_beta_" ^ o.n) k tail in
    [law pref (if dep then "section" else "run") [];
     beta v (if dep then "beta_pt" else "at_pt") [];
     beta p (if dep then "beta_first" else "rec_first") [];
     beta q (if dep then "beta_second" else "rec_second") cmp;
     beta w (if dep then "beta_film" else "rec_film") cmp] in
  owner s ([alias s.h "F" [];alias v.n "pt" [];alias p.n "first" [];alias q.n "second" cmp;
            alias w.n "film" cmp;alias (p.n ^ "_lift") "R" []] @ methods true @ methods false)

let faces index s = match s.ops with
  | [v;p;q;w] -> routes index s v p q w
  | _ -> panel index s
