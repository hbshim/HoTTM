(* A stage attaches all cells of its last dimension simultaneously. Read
   every lower method through the equivalences for its actual boundary.
   The very same lower laws are then used to align the next observation. *)
open Hit_syntax
open Hit_plan
(* At each stage the cell and method live in a common universe, with
   families of types one level above. Independent fresh instances here
   force Rocq to expand earlier suspension cones during conversion. Use
   the checked abstract context, so no parameter count or order is baked
   into the generator. Rocq still checks the specialised application. *)
let instance path =
  let gr=Nametab.locate (Libnames.qualid_of_string path) in
  let ctx=Environ.universes_of_global (Global.env ()) gr in
  let _,size=UVars.AbstractContext.size ctx in
  let upper=Univ.Constraints.fold (function
    | _,Univ.Lt,u -> Univ.Level.Set.add u
    | _ -> Fun.id) (UVars.UContext.constraints (UVars.AbstractContext.repr ctx)) Univ.Level.Set.empty in
  let level i=if Univ.Level.Set.mem (Univ.Level.var i) upper then "sf__large" else "sf__height" in
  path ^ "@{" ^ words (List.init size level) ^ "}"
let api name = instance (support ^ "Alignment." ^ name)
let disc name = instance (support ^ "Disc." ^ name)
let uniform name = instance (support ^ "Uniform." ^ name)
let batch name = instance (support ^ "Batch." ^ name)
let rec depth = function 0 -> "Nat.zero" | n -> call "Nat.succ" [depth (n-1)]
let fn x t v = fmt "(fun (%s : %s) => %s)" x t v
let tup x y = fmt "(%s,%s)" x y
let sides s t =
  let n,xs=head t in let o=find s.ops n in
  pair (sub (instantiate o xs) o.ty)
let boundary s o =
  if o.dim=0 then [] else
  let rec chain k (x,y) =
    if k=1 then [x,y] else chain (k-1) (sides s x) @ [x,y] in
  chain o.dim (pair o.ty)
let rec rim image = function
  | [] -> assert false
  | [x,y] -> tup (image x) (image y)
  | (x,y)::rest -> tup (image x) (tup (image y) (rim image rest))
let rec stage s d =
  let ps=ids s.params and binder=bind s.params in
  let top=level s d and prior=List.filter (fun o -> o.dim<d) s.ops in
  let field o = o.n ^ " : " ^ pi o.bs (show o.ty) in
  if d=1 then [fmt "Higher Inductive %s %s := %s" s.h binder
      (String.concat "; " (group (List.map field (level s 0)) :: List.map field top))]
  else
  let lower=stage {s with ops=prior} (d-1) in
  let rev=ref [] in
  let emit pat=Printf.ksprintf (fun cmd -> rev:=cmd::!rev) pat in
  let owner=s.h ^ "_HIT" and base="sf__Lower." ^ s.h ^ "_HIT." in
  let old n xs = explicit (base ^ n) ps xs in
  let arg f t = let n,xs=head t in f n (List.map show xs) in
  let src=arg old and pub=arg call in
  let nm stem o="sf__" ^ stem ^ "_" ^ o.n in
  let local stem o=call (nm stem o) (ids o.bs) in
  let def stem o value = emit "Definition %s %s := %s" (nm stem o) (bind o.bs) value; local stem o in
  (* Name a frame once per telescope. This preserves the exact comparisons
     when the same boundary occurs in several later cells. *)
  let frames=Hashtbl.create 31 and serial=ref 0 in
  let share o term =
    match Hashtbl.find_opt frames (o.bs,term) with
    | Some value -> value
    | None ->
      incr serial;
      let name="sf__frame" ^ string_of_int !serial in
      emit "Definition %s %s := %s" name (bind o.bs) term;
      let value=call name (ids o.bs) in
      Hashtbl.add frames (o.bs,term) value; value in
  let h0=old s.h [] and n=depth (d-1) in
  emit "Module %s" owner;
  emit "Local Unset Implicit Arguments";
  emit "Module sf__Lower";
  List.iter (fun c -> emit "%s" c) lower;
  emit "End sf__Lower";
  emit "Local Set Elimination Schemes";
  let labels=call "sf__Labels" ps in
  let constructor o=nm "tag" o ^ " : " ^ pi o.bs labels in
  emit "Inductive sf__Labels %s : Type := | %s" binder (String.concat " | " (List.map constructor top));
  let fold ty methods=explicit "sf__Labels_rect" ps (fn "sf__l" labels ty::methods) in
  emit "Section sf__Params";
  emit "Universes sf__height sf__large";
  emit "Constraint sf__height < sf__large";
  if ps<>[] then emit "Context %s" binder;
  let target=call (uniform "rim") [n;h0] in
  emit "Definition sf__rim : %s → %s := %s" labels target
    (fold target (List.map (fun o -> lam o.bs (rim src (boundary s o))) top));
  let tag o=explicit (nm "tag" o) ps (ids o.bs) in
  let args=[n;h0;labels;"sf__rim"] in
  let j=explicit (batch "Family.into") args [] in
  emit "Definition %s := %s" s.h (explicit (batch "Family.Family") args []);
  let lift j (x,y) = call "@ap@{sf__height}" ["_";"_";j;src x;src y] in
  List.iter (fun o ->
    let ty=if o.dim=0 then s.h else show o.ty in
    let value=if o.dim<d then call (List.fold_left lift j (boundary s o)) [src (at o)]
      else explicit (batch "attached") args [tag o] in
    emit "Definition %s %s : %s := %s" o.n (bind o.bs) ty value) s.ops;
  let on k="sf__on_" ^ k in
  let meth=arg (fun k -> call (on k)) in
  let p="sf__P" and low="sf__lower" and result=s.h ^ "_rect" in
  let oldp=fn "sf__x" h0 (call p [call j ["sf__x"]]) in
  let context dep o =
    let rec ty b = function
      | [] -> if dep then call b [pub (at o)] else b
      | [x,y] -> if dep then call (instance "Sig.lift") [b;pub (at o);meth x;meth y] else meth x ^ " = " ^ meth y
      | (x,y)::xs -> ty (call (disc "over") [b;meth x;meth y]) xs in
    emit "Context (%s : %s)" (on o.n) (pi o.bs (ty p (boundary s o))) in
  emit "Section sf__Dependent";
  emit "Context (%s : %s → Type@{sf__height})" p s.h;
  List.iter (context true) s.ops;
  let id_motive t a=fn "sf__x" t (call "id_equiv" [call a ["sf__x"]]) in
  let base_map=id_motive h0 oldp in
  let next_map a b m j (x,y) =
    fn "sf__p" (src x ^ " = " ^ src y)
      (call (instance (support ^ "Compare.change")) [j;b;a;m;"sf__p";meth x;meth y]) in
  let methods=List.map (fun o ->
    let rec pull a b m j = function
      | [] -> call m [src (at o);meth (at o)]
      | ((x,y) as pair)::xs ->
        let t=call (disc "over") [a;call m [src x;meth x];call m [src y;meth y]] in
        pull (share o t) (share o (call (disc "over") [b;meth x;meth y]))
          (share o (next_map a b m j pair)) (share o (lift j pair)) xs in
    let value=pull oldp p base_map j (boundary s o) in
    ignore(def "method" o value);nm "method" o) prior in
  let data=oldp::methods in
  emit "Definition %s := %s" low (old result data);
  let lower_rule=arg (fun k xs -> old (result ^ "_beta_" ^ k) (data @ xs)) in
  let beta result=arg (fun k xs -> call (result ^ "_beta_" ^ k) xs) in
  let frame_at o public =
    let rec go a b m j f t h g e = function
      | [] -> [], (if public then call (api "combine") [j;b;g;t;e;
          call (api "read") [j;b;a;m;t;f;h;"(u:=" ^ meth (at o) ^ ")";lower_rule (at o)]] else "")
      | ((x,y) as pair)::xs ->
        let read z=call (api "read") [j;b;a;m;t;f;h;"(x:=" ^ src z ^ ")";"(u:=" ^ meth z ^ ")";lower_rule z] in
        let l=share o (read x) and r=share o (read y) in
        let cell=pub (at o) in
        let step=if o.dim<>d then "" else
          let more=match xs with [] -> [cell] | _ -> [depth (List.length xs-1);rim src xs;cell] in
          if public then call (api (if xs=[] then "final" else "advance")) ([j;b;g;t;e;l;r] @ more)
          else call (api (if xs=[] then "close" else "align")) ([j;b;t;l;r] @ more) in
        let step=if step="" then step else share o step in
        if xs=[] && o.dim=d then [step],"" else
        let w=lower_rule x and z=lower_rule y in
        let a'=call (disc "over") [a;call m [src x;meth x];call m [src y;meth y]] in
        let b'=call (disc "over") [b;meth x;meth y] in
        let m'=next_map a b m j pair in
        let f'=call (api "corrected_action") [f;w;z] in
        let t'=call (api "next") [j;b;t;l;r] in
        let h'=call (api "descend") [j;b;a;m;t;f;h;"(u:=" ^ meth x ^ ")";"(v:=" ^ meth y ^ ")";w;z] in
        let g',e'=if public then
          call (api "corrected_action") [g;beta result x;beta result y],call (api "link") [j;b;g;t;e;l;r]
          else "","" in
        let save a=if a="" then a else share o a in
        let rest,law=go (save a') (save b') (save m') (save (lift j pair))
          (save f') (save t') (save h') (save g') (save e') xs in
        step::rest,law in
    go oldp p base_map j low low (fn "sf__x" h0 "(refl (sf__lower sf__x))") result (call "refl" [low]) (boundary s o) in
  let choice o =
    let shifts,_=frame_at o false in
    List.fold_right (fun e w -> call "Equiv.inverse" [e;w]) shifts (meth (at o)) in
  List.iter (fun o -> ignore(def "choice" o (choice o))) top;
  let target=explicit (batch "method") args [p;low;"sf__l"] in
  emit "Definition sf__choices := %s" (fold target (List.map (nm "choice") top));
  let data=[p;low;"sf__choices"] in
  emit "Definition %s := %s" result (explicit (batch "section") args data);
  let law o v=emit "Definition %s_beta_%s %s := %s" result o.n (bind o.bs) v in
  List.iter (fun o -> law o (snd (frame_at o true))) prior;
  List.iter (fun o ->
    let recov=explicit (batch "beta_cell") args (data @ [tag o]) in
    let shifts,_=frame_at o false and steps,_=frame_at o true in
    let rec prove es hs goal = match es,hs with
      | [],[] -> recov
      | e::es,h::hs -> call (api "carry_beta") [e;h;goal;prove es hs (call "Equiv.inverse" [e;goal])]
      | _ -> assert false in
    law o (prove (List.rev shifts) (List.rev steps) (meth (at o)))) top;
  emit "End sf__Dependent";
  emit "Section sf__Ordinary";
  emit "Context (%s : Type@{sf__height})" p;
  List.iter (context false) s.ops;
  let const=fn "sf__x" s.h p and recursor=s.h ^ "_rec" in
  let base=fn "sf__x" s.h (call "id_equiv" [p]) in
  let rec transform o a m = function
    | [] -> a,m
    | (x,y)::xs ->
      let a'=call (disc "over") [a;"(x:=" ^ pub x ^ ")";"(y:=" ^ pub y ^ ")";call m [pub x;meth x];call m [pub y;meth y]] in
      let m'=fn "sf__p" (pub x ^ " = " ^ pub y)
        (call (api "constant_change") [a;m;"sf__p";meth x;meth y]) in
      transform o (share o a') (share o m') xs in
  let dargs=const::List.map (fun o ->
    let _,m=transform o const base (boundary s o) in
    ignore(def "constant" o (call m [pub (at o);meth (at o)])); nm "constant" o) s.ops in
  emit "Definition %s := %s" recursor (call result dargs);
  let drule=arg (fun k xs -> call (result ^ "_beta_" ^ k) (dargs @ xs)) in
  List.iter (fun o ->
    let rec go a m f g h = function
      | [] -> call (api "constant_read") [a;m;g;f;h;"(u:=" ^ meth (at o) ^ ")";drule (at o)]
      | ((x,y) as pair)::xs ->
        let a',m'=transform o a m [pair] in
        let f'=call (api "corrected_action") [f;drule x;drule y] in
        let g'=fmt "(fun sf__p : %s = %s => %s)" (pub x) (pub y)
          (call (disc "move") ["(@eq _)";beta recursor x;beta recursor y;call "ap" [g;"sf__p"]]) in
        let h'=call (api "constant_descend") [a;m;g;f;h;"(u:=" ^ meth x ^ ")";"(v:=" ^ meth y ^ ")";drule x;drule y] in
        go a' m' (share o f') (share o g') (share o h') xs in
    emit "Definition %s_beta_%s %s := %s" recursor o.n (bind o.bs)
      (go const base recursor recursor (fn "sf__x" s.h ("(refl (" ^ recursor ^ " sf__x))")) (boundary s o))) s.ops;
  emit "End sf__Ordinary";
  emit "End sf__Params";
  emit "End %s" owner;
  emit "Export %s (%s)" owner (String.concat ", " (public s));
  List.rev !rev
