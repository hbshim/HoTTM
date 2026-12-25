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
    fmt "Inductive %s %s : %s := | %s" s.h params sort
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
