(* A relative three-cell with an arbitrary edge word on either side.
   Keep the paths identifying the two readings of each word. The lower
   section uses their inverse images. The top observation uses the very
   same identifications in the forward direction. *)
open Hit_syntax
open Hit_plan
open Hit_globular

let word_api name = instance (support ^ "WordAlignment." ^ name)
let op word = match word with
  | Inverse x | App (Ref "HoTTM.Foundation.Equality.Eq.inv",[x]) -> [x]
  | Concat (x,y) | App (Ref "HoTTM.Foundation.Equality.Eq.concat",[x;y]) -> [x;y]
  | _ -> []
let composite o = o.dim = 2 &&
  let a,b=pair o.ty in List.exists (function App (Ref "refl",_) -> true | x -> op x<>[]) [a;b]

let stage s lower =
  let prior=List.filter (fun o -> o.dim<3) s.ops and cells=level s 3 in
  let ps=ids s.params and binder=bind s.params in
  let cmds=ref [] in
  let emit fmt=Printf.ksprintf (fun t -> cmds:=t::!cmds) fmt in
  let local stem o = "sf__" ^ stem ^ "_" ^ o.n in
  let put name o value = emit "Definition %s %s := %s" name (bind o.bs) value in
  let arg f t=let n,xs=head t in f n (List.map show xs) in
  let old k=explicit ("sf__Lower." ^ s.h ^ "_HIT." ^ k) ps in
  let src=arg old and pub=arg call in
  let method_ k="sf__on_" ^ k in
  let meth=arg (fun n -> call (method_ n)) in
  let inner k=arg (fun n -> call ("sf__" ^ k ^ "_" ^ n)) in
  let wop name=instance (support ^ "Words." ^ name) in
  let rec word f inv cat id t=match op t,t with
    | [],App (Ref "refl",[x]) -> id x
    | [],_ -> f t
    | xs,_ -> call (if List.length xs=1 then inv else cat) (List.map (word f inv cat id) xs) in
  let base f=word f "Eq.inv" "Eq.concat" (fun x -> call "refl" [f x]) in
  let previous=base src in
  let displayed p pts f at_point=word f "Sig.lift_inv" "Sig.lift_concat" (fun x ->
    fmt "((refl %s) :> Sig.lift %s (refl %s) %s %s)" (at_point x) p (pts x) (at_point x) (at_point x)) in
  let points o t=Hit_plan.boundary (endpoints (s.params @ o.bs)) s.ops t in
  let face t=sides s t in
  let rim o=
    let a,b=pair o.ty in let l,r=face a in let x,y=points o l in
    tup (src x) (tup (src y) (tup (previous l) (tup (previous r) (tup (src a) (src b))))) in
  let n=depth 2 and x0=old s.h [] in
  let owner=s.h ^ "_HIT" in
  emit "Module %s" owner;
  emit "Local Unset Implicit Arguments";
  emit "Module sf__Lower";
  List.iter (fun cmd -> emit "%s" cmd) lower;
  emit "End sf__Lower";
  emit "Local Set Elimination Schemes";
  let labels=call "sf__Labels" ps in
  let constructor o=local "tag" o ^ " : " ^ pi o.bs labels in
  emit "Inductive sf__Labels %s : Type := | %s" binder (String.concat " | " (List.map constructor cells));
  let fold ty methods=explicit "sf__Labels_rect" ps (fn "sf__l" labels ty::methods) in
  emit "Section sf__Params";
  emit "Universes sf__height sf__large";
  emit "Constraint sf__height < sf__large";
  if ps<>[] then emit "Context %s" binder;
  let target=call (uniform "rim") [n;x0] in
  emit "Definition sf__rim : %s → %s := %s" labels target
    (fold target (List.map (fun o -> lam o.bs (rim o)) cells));
  let tag o=explicit (local "tag" o) ps (ids o.bs) in
  let args=[n;x0;labels;"sf__rim"] in
  let j=explicit (batch "Family.into") args [] in
  let raw o=explicit (batch "attached") args [tag o] in
  emit "Definition %s := %s" s.h (explicit (batch "Family.Family") args []);
  let rec fact t=match op t with
    | [] -> call "refl" [call "ap" [j;previous t]]
    | xs -> call (wop (if List.length xs=1 then "negative" else "times")) (j::List.map fact xs) in
  let shift (l,r)=call (disc "move") ["(@eq _)";fact l;fact r] in
  let on o=let x,y=points o (fst (pair o.ty)) in
    explicit (instance "ap") ["_";"_";j;src x;src y] [] in
  List.iter (fun o ->
    let z=at o in
    let term=match o.dim with
      | 0 -> call j [src z]
      | 1 -> call "ap" [j;src z]
      | 2 -> call (shift (pair o.ty)) [call "ap" [on o;src z]]
      | _ -> call "ap" [shift (face (fst (pair o.ty)));raw o] in
    emit "Definition %s %s : %s := %s" o.n (bind o.bs) (if o.dim=0 then s.h else show o.ty) term) s.ops;
  let p="sf__P" and rect=s.h ^ "_rect" and recursor=s.h ^ "_rec" in
  let low="sf__lower" in
  let oldp=fn "sf__x" x0 (call p [call j ["sf__x"]]) in
  let context dep o =
    let ty=if o.dim=0 then (if dep then call p [pub (at o)] else p)
      else let l,r=pair o.ty in
      let a=if dep then displayed p pub meth meth else base meth in
      if not dep then a l ^ " = " ^ a r
      else let b=match o.dim with
        | 1 -> p
        | 2 -> let x,y=points o l in call (disc "over") [p;meth x;meth y]
        | _ -> let v,w=face l in let x,y=points o v in
          call (disc "over") [call (disc "over") [p;meth x;meth y];a v;a w] in
      call (instance "Sig.lift") [b;pub (at o);a l;a r] in
    emit "Context (%s : %s)" (method_ o.n) (pi o.bs ty) in
  emit "Section sf__Dependent";
  emit "Context (%s : %s → Type@{sf__height})" p s.h;
  List.iter (context true) s.ops;
  let lower_data=oldp::List.map (local "method") prior in
  let beta=arg (fun k xs -> old (rect ^ "_beta_" ^ k) (lower_data @ xs)) in
  let rec law t=match op t,t with
    | [],App (Ref "refl",[x]) -> call "refl" [call "refl" [meth x]]
    | [],_ -> beta t
    | xs,_ -> call (wop (if List.length xs=1 then "dnegative" else "dtimes")) (low::List.map law xs) in
  let reindex t=call (instance "lift_reindex_equiv") [j;p;previous t] in
  let rec push t=match op t,t with
    | [],App (Ref "refl",[x]) -> call "refl" [call "refl" [meth x]]
    | [],_ -> call "Equiv.counit" [reindex t;meth t]
    | xs,_ -> call (word_api (if List.length xs=1 then "invert" else "multiply"))
        ([j;p] @ List.map fact xs @ List.map push xs) in
  let frame o (l,r)=
    let x,y=points o l in
    let over b=call (disc "over") [b;meth x;meth y] in
    let map=explicit (instance "ap") ["_";"_";j;src x;src y] [] in
    let m=fn "sf__q" (src x ^ " = " ^ src y)
        (call (instance "lift_reindex_equiv") [j;p;"sf__q";"(u:=" ^ meth x ^ ")";"(v:=" ^ meth y ^ ")"]) in
    let set n v="(" ^ n ^ ":=" ^ v ^ ")" in
    let h=displayed oldp src (inner "method") meth and k=displayed p pub meth meth in
    [map;over oldp;over p;m;fact l;fact r;set "s" (h l);set "t" (h r);
     set "d" (k l);set "e" (k r);push l;push r] in
  let eqv t=inner "comparison" t in
  List.iter (fun o ->
    let z=at o in let value=match o.dim with
      | 0 -> meth z
      | 1 -> call "Equiv.inverse" [reindex z;meth z]
      | _ ->
        put (local "comparison" o) o (call (word_api "reframe") (frame o (pair o.ty) @ [src z]));
        call "Equiv.inverse" [eqv z;meth z] in
    put (local "method" o) o value) prior;
  emit "Definition %s := %s" low (old rect lower_data);
  List.iter (fun o ->
    let a,b=pair o.ty in let l,r=face a in let x,y=points o l in
    let f=fn "sf__q" (src x ^ " = " ^ src y) (call "apd" [low;"sf__q"]) in
    put (local "comparison" o) o (call (word_api "top") (frame o (l,r) @
      [f;law l;law r;"(c:=" ^ src a ^ ")";"(c':=" ^ src b ^ ")";
       "(i:=" ^ meth a ^ ")";"(j:=" ^ meth b ^ ")";beta a;beta b;raw o]));
    put (local "choice" o) o (call "Equiv.inverse" [eqv (at o);meth (at o)])) cells;
  let target=explicit (batch "method") args [p;low;"sf__l"] in
  emit "Definition sf__choices := %s" (fold target (List.map (local "choice") cells));
  let data=[p;low;"sf__choices"] in
  emit "Definition %s := %s" rect (explicit (batch "section") args data);
  List.iter (fun o ->
    let z=at o in let value=match o.dim with
      | 0 -> call "refl" [call rect [pub z]]
      | 1 -> call (support ^ "Cone.compare") [j;rect;fact z;call (wop "edge") [j;p;low;fact z;"(d:=" ^ meth z ^ ")";beta z]]
      | _ -> let w=if o.dim=2 then beta z else explicit (batch "beta_cell") args (data @ [tag o]) in
        call "Eq.concat" [call "ap" [eqv z;w];call "Equiv.counit" [eqv z;meth z]] in
    if o.dim=2 then begin
      let l,r=pair o.ty in
      let section=fn "sf__x" x0 (call rect [call j ["sf__x"]]) in
      let image=call (disc "adjusted") [section;src z;law l;law r] in
      emit "Definition %s_beta_%s %s : %s = %s := %s" rect o.n (bind o.bs)
        (call (eqv z) [image]) (meth z) value
    end else put (rect ^ "_beta_" ^ o.n) o value) s.ops;
  emit "End sf__Dependent";
  emit "Section sf__Ordinary";
  emit "Context (%s : Type@{sf__height})" p;
  List.iter (context false) s.ops;
  let const=fn "sf__x" s.h p in
  let rec compare t=match op t,t with
    | [],App (Ref "refl",[x]) -> call "refl" [call (word_api "constant") [call "refl" [pub x];call "refl" [meth x]]]
    | [],_ -> call "refl" [inner "constant" t]
    | xs,_ -> call (word_api (if List.length xs=1 then "constant_invert" else "constant_multiply"))
        (List.map compare xs) in
  let edge_family o (l,r) =
    let x,y=points o l in
    let a=call (disc "over") [const;meth x;meth y] in
    let g=fn "sf__q" (pub x ^ " = " ^ pub y)
      (call (word_api "constant") ["sf__q";"(u:=" ^ meth x ^ ")";"(v:=" ^ meth y ^ ")"]) in
    a,g,call (word_api "constant_face") [a;g;compare l;compare r] in
  List.iter (fun o ->
    let z=at o in let value=if o.dim=0 then meth z else
      let e=match o.dim with
        | 1 -> let l,r=pair o.ty in call (word_api "constant")
            [pub z;"(u:=" ^ meth l ^ ")";"(v:=" ^ meth r ^ ")"]
        | 2 -> let _,_,k=edge_family o (pair o.ty) in call k [pub z]
        | _ -> let i,k=pair o.ty in let l,r=face i in
          let a,_,b=edge_family o (l,r) in
          let h=displayed const pub (inner "constant") meth in
          let d=call (disc "over") [a;h l;h r] in
          call (word_api "constant_face") [d;b;compare i;compare k;pub z] in
      put (local "ordinary" o) o e;
      call (inner "ordinary" z) [meth z] in
    put (local "constant" o) o value) s.ops;
  let dargs=const::List.map (local "constant") s.ops in
  emit "Definition %s := %s" recursor (call rect dargs);
  List.iter (fun o ->
    let z=at o and w=call (rect ^ "_beta_" ^ o.n) (dargs @ ids o.bs) in
    let v=match o.dim with
      | 0 -> w
      | 1 -> call (word_api "restored") [recursor;w]
      | _ -> call (word_api "forget") [inner "ordinary" z;w] in
    put (recursor ^ "_beta_" ^ o.n) o v) s.ops;
  emit "End sf__Ordinary";
  emit "End sf__Params";
  emit "End %s" owner;
  emit "Export %s (%s)" owner (String.concat ", " (public s));
  List.rev !cmds
