(* Flat signatures and named methods. Each generated sentence goes through
   Rocq elaboration and the kernel. The graph syntax stays in Hit_declare. *)
open Hit_syntax
open Hit_plan
(* One binder context per distinct instantiated subword. The old graph
   translation checks the endpoint substitutions on both generated graphs. *)
type word = { t:expr; ctx:binders; num:string; kids:word list }
let children = function
  | Inverse p | App(Ref "HoTTM.Foundation.Equality.Eq.inv",[p]) -> [p]
  | Concat(p,q) | App(Ref "HoTTM.Foundation.Equality.Eq.concat",[p;q]) -> [p;q]
  | _ -> []
let derive s =
  let ps = ids s.params and vertices = level s 0 and edges = level s 1 and faces = level s 2 in
  let cmds = ref [] and nodes = ref [] in
  let emit pat = Printf.ksprintf (fun t -> cmds:=t::!cmds) pat in
  let rec walk ctx t =
    match List.find_opt (fun w -> w.ctx=ctx && w.t=t) !nodes with
    | Some w -> w
    | None ->
      let kids = List.map (walk ctx) (children t) in
      let w = {t;ctx;num=string_of_int (List.length !nodes);kids} in
      nodes:= !nodes @ [w]; w in
  List.iter (fun o -> ignore(walk o.bs (at o))) edges;
  let sides o = let l,r = pair o.ty in walk o.bs l,walk o.bs r in
  List.iter (fun o -> ignore(sides o)) faces;
  let num o = string_of_int (List.length (List.filter (fun x -> x.n < o.n) s.ops)) in
  let label o = (if o.dim=0 then "sf__v" else "sf__e") ^ num o in
  let on n = "sf__on_" ^ n in
  let core = "sf__Core." in
  let graph = core ^ (if edges=[] then "" else "Graph_HIT.") in
  let space = core ^ "Space_HIT." in
  let j = explicit (space ^ "sf__embed") ps [] in
  let arg how t = let n,xs = head t in let args=List.map show xs in
    match how with
    | `In -> call (label (find s.ops n)) args
    | `Graph prefix -> explicit (prefix ^ label (find s.ops n)) ps args
    | `Public -> call n args
    | `Dep | `Method -> call (on n) args in
  let rec word how w =
    match w.kids,w.t with
    | [],App(Ref "refl",[x]) ->
      let a = arg how x in
      if how=`Dep then fmt "((refl %s) :> Sig.lift sf__P (refl %s) %s %s)" a (arg `Public x) a a
      else call "refl" [a]
    | [],t -> arg how t
    | kids,_ ->
      let inv=List.length kids=1 in
      let op = if how=`Dep then (if inv then "Sig.lift_inv" else "Sig.lift_concat")
        else if inv then "Eq.inv" else "Eq.concat" in
      call op (List.map (word how) kids) in
  let gw = word (`Graph graph) and pub = word `Public in
  let local stem w = call ("sf__" ^ stem ^ w.num) (ids w.ctx) in
  let fact = local "F" in
  let op dep w = "HoTTM.Mathematics.CellAttachment.Words." ^ (if dep then "d" else "") ^ (if List.length w.kids=1 then "negative" else "times") in
  let op_at dep f w rule = if w.kids=[] then "refl _" else call (op dep w) (f::List.map rule w.kids) in
  let def n bs ty value = emit "Definition %s %s : %s := %s" n (bind bs) ty value in
  let define stem w = def ("sf__" ^ stem ^ w.num) w.ctx in
  let carrier name = call name ps in
  let header name = name ^ " " ^ bind s.params in
  let pt o = label o ^ " : " ^ pi o.bs (carrier "Graph") in
  let body pts lines = String.concat "; " (group pts :: lines) in
  let tip o = "sf__tip" ^ num o and seam o = "sf__seam" ^ num o and rim o = "sf__rim" ^ num o in
  let frame o =
    let l,r=sides o in words [j;gw l;gw r;explicit (space ^ seam o) ps (ids o.bs);fact l;fact r] in
  let owner = s.h ^ "_HIT" in
  emit "Module %s" owner;
  emit "Local Unset Implicit Arguments";
  emit "Module sf__Core";
  if edges=[] then emit "Inductive %s : Type := %s" (header "Graph") (String.concat " | " (List.map pt vertices))
  else begin
    let line o = let l,r=pair o.ty in label o ^ " : " ^ pi o.bs (arg `In l ^ " = " ^ arg `In r) in
    emit "Higher Inductive %s := %s" (header "Graph") (body (List.map pt vertices) (List.map line edges))
  end;
  List.iter (fun o -> let l,r=sides o in
    emit "Definition %s %s := HoTTM.Mathematics.CellAttachment.Boundary.rim %s %s" (header (rim o)) (bind o.bs) (word (`Graph "") l) (word (`Graph "") r)) faces;
  let tips = List.map (fun o -> tip o ^ " : " ^ pi o.bs (carrier "Space")) faces in
  let line o = seam o ^ " : " ^ pi (o.bs @ ["sf__w",Ref "HoTTM.Mathematics.CellAttachment.Boundary.Rim_HIT.Rim"])
    ("sf__embed " ^ call (rim o) (ps @ ids o.bs @ ["sf__w"]) ^ " = " ^ call (tip o) (ids o.bs)) in
  emit "Higher Inductive %s := %s" (header "Space")
    (body (("sf__embed : " ^ carrier "Graph" ^ " → " ^ carrier "Space")::tips) (List.map line faces));
  emit "End sf__Core";
  emit "Section sf__Parameters";
  if ps<>[] then emit "Context %s" (bind s.params);
  emit "Definition %s := %s" s.h (explicit (space ^ "Space") ps []);
  List.iter (fun o -> def o.n o.bs s.h (call j [arg (`Graph graph) (at o)])) vertices;
  List.iter (fun o -> let l,r=pair o.ty in def o.n o.bs (show l ^ " = " ^ show r)
    (call "ap" [j;gw (walk o.bs (at o))])) edges;
  List.iter (fun w -> define "F" w (fmt "ap %s %s = %s" j (gw w) (pub w)) (op_at false j w fact)) !nodes;
  List.iter (fun o -> let l,r=sides o in def o.n o.bs (pub l ^ " = " ^ pub r) ("HoTTM.Mathematics.CellAttachment.Boundary.surface " ^ frame o)) faces;
  let eliminate dep =
    let mode = if dep then "rect" else "rec" in
    let stem t = mode ^ "_" ^ t in
    let pref = s.h ^ "_" ^ mode and f = "sf__" ^ stem "graph" and target = "sf__P" in
    let act = if dep then "apd" else "ap@{sf__k}" in
    let meth w = word (if dep then `Dep else `Method) w in
    let m = local (stem "m") and coh = local (stem "coh") in
    let beta n = pref ^ "_beta_" ^ n in
    let gen o = arg `Public (at o) and given o = arg `Method (at o) in
    let section = "sf__" ^ mode in emit "Section %s" section;
    (* Align the repeated cone terms in the seam law. The motive and the
       comparison level stay independent for elimination into small fibers.
       See Tests/HIT/CellUniverses.v for both orders and the face bounds. *)
    if dep then emit "Universe sf__m sf__k" else emit "Universe sf__k";
    emit "Context (%s : %s)" target (if dep then s.h ^ " → Type@{sf__m}" else "Type@{sf__k}");
    List.iter (fun o ->
      let ty = match o.dim with
        | 0 -> if dep then call target [gen o] else target
        | 1 -> let l,r=pair o.ty in let x=arg `Method l and y=arg `Method r in
          if dep then call "Sig.lift" [target;gen o;x;y] else x ^ " = " ^ y
        | _ -> let l,r=sides o in
          if dep then call "HoTTM.Mathematics.CellAttachment.Disc.cell" [target;gen o;meth l;meth r] else meth l ^ " = " ^ meth r in
      emit "Context (%s : %s)" (on o.n) (pi o.bs ty)) s.ops;
    let mot = if dep then fmt "(fun sf__x => %s (%s sf__x))" target j
              else if edges=[] then "(fun _ => sf__P)" else target in
    let lift o =
      if dep then lam o.bs (call "Equiv.inverse" [call "lift_reindex_equiv" [j;target;gw (walk o.bs (at o))];given o])
      else on o.n in
    let gdata = mot :: List.map (fun o -> on o.n) vertices @ List.map lift edges in
    emit "Definition %s := %s" f (explicit (graph ^ "Graph_" ^ (if edges=[] then "rect" else mode)) ps gdata);
    let prod w = if List.length w.kids=2 then "product" else "opposite" in
    let is_edge w = w.kids=[] && fst (head w.t)<>"refl" in
    let edge_at w = let n,xs=head w.t in find s.ops n,List.map show xs in
    List.iter (fun w ->
      let lhs = if dep then call "lift_reindex_eq_equiv" [j;target;fact w;call act [f;gw w]] else call act [f;gw w] in
      let rhs = if is_edge w then
          let o,xs = edge_at w in let rule=explicit (graph ^ "Graph_" ^ mode ^ "_beta_" ^ label o) ps (gdata @ xs) in
          if dep then call "HoTTM.Mathematics.CellAttachment.Words.edge" [j;target;f;fact w;"(d:=" ^ meth w ^ ")";rule] else rule
        else if dep && w.kids<>[] then call ("HoTTM.Mathematics.CellAttachment.Words." ^ prod w) ([j;target;f] @ List.map fact w.kids @ List.map m w.kids)
        else op_at false f w m in
      define (stem "m") w (lhs ^ " = " ^ meth w) rhs) !nodes;
    let pargs o = words [frame o;target;f] in
    let apex o = let l,_=sides o in let _,y=boundary (endpoints (s.params @ o.bs)) s.ops l.t in
      lam o.bs (if dep then par (words ["HoTTM.Mathematics.CellAttachment.Boundary.apex@{_ _ _ _ _ sf__m sf__k sf__k}";pargs o;given o]) else arg `Method y) in
    let band o = let l,r=sides o in
      let a=if dep then "HoTTM.Mathematics.CellAttachment.Boundary.band@{_ _ _ _ _ sf__m sf__k sf__k} " ^ pargs o else words ["HoTTM.Mathematics.CellAttachment.Boundary.strip";gw l;gw r;target;f] in
      lam o.bs (call a [m l;m r;given o]) in
    let data = [target;f] @ List.map apex faces @ List.map band faces in
    def pref [] (if dep then "forall sf__x, sf__P sf__x" else s.h ^ " → sf__P")
      (explicit (space ^ "Space_" ^ mode) ps data);
    List.iter (fun o -> def (beta o.n) o.bs (words [pref;gen o;"=";given o]) "refl _") vertices;
    let law w = if is_edge w then let o,xs=edge_at w in call (beta o.n) xs else local (stem "law") w in
    let rec public_law w =
      if is_edge w then law w else if w.kids=[] then fmt "((refl _) :> %s %s %s = %s)" act pref (pub w) (meth w)
      else op_at dep pref w public_law in
    let internal w = call (if dep then "HoTTM.Mathematics.CellAttachment.Cone.compare" else "HoTTM.Mathematics.CellAttachment.Cone.compare_map@{_ _ _ sf__k}") [j;pref;fact w;m w] in
    List.iter (fun w ->
      let ty=words [act;pref;pub w;"=";meth w] in
      if is_edge w then begin
        let o,_=edge_at w in if w.ctx=o.bs && w.t=at o then def (beta o.n) w.ctx ty (internal w)
      end else define (stem "law") w ty (if w.kids=[] then internal w else op_at dep pref w law);
      let proof=if w.kids=[] then "refl _" else
        let comp = "HoTTM.Mathematics.CellAttachment.Words.compare_" ^ (if dep then "d" else "") ^ prod w in
        let a=call comp ([j] @ List.map fact w.kids @ [pref] @ List.map m w.kids) in
        let b=call (if List.length w.kids=2 then "HoTTM.Mathematics.CellAttachment.Disc.pair_action" else "ap")
          (call (op dep w) [pref]::List.map coh w.kids) in
        call "Eq.concat" [a;b] in
      define (stem "coh") w (internal w ^ " = " ^ law w) proof) !nodes;
    List.iter (fun o -> let l,r=sides o in
      let obs=if dep then "HoTTM.Mathematics.CellAttachment.Boundary.observe_action" else "HoTTM.Mathematics.CellAttachment.Boundary.inspect_map@{_ sf__k}" in
      let read=call obs [frame o;pref;m l;m r] in
      let b=if dep then "HoTTM.Mathematics.CellAttachment.Boundary.observe_beta@{_ _ _ _ _ sf__m sf__k} " ^ frame o else words ["HoTTM.Mathematics.CellAttachment.Boundary.inspect_beta";gw l;gw r] in
      let trace=fmt "(fun sf__w => %s %s %s)" act pref (explicit (space ^ seam o) ps (ids o.bs @ ["sf__w"])) in
      let rule=explicit (space ^ "Space_" ^ mode ^ "_beta_" ^ seam o) ps (data @ ids o.bs) in
      let result=call b [target;f;m l;m r;given o;trace;rule] in
      let image=call (if dep then "HoTTM.Mathematics.CellAttachment.Disc.adjusted" else "HoTTM.Mathematics.CellAttachment.Disc.corrected@{_ sf__k sf__k}") [pref;gen o] in
      def (beta o.n) o.bs (call image [public_law l;public_law r] ^ " = " ^ given o)
        (call "HoTTM.Mathematics.CellAttachment.Words.replace" [image;coh l;coh r;call "Eq.concat" [read;result]])) faces;
    emit "End %s" section in
  eliminate false; eliminate true;
  emit "End sf__Parameters";
  emit "End %s" owner;
  let names=List.map (fun o -> o.n) s.ops in
  let exports=s.h::names @ List.concat_map (fun m -> let p=s.h ^ "_" ^ m in
    p::List.map (fun n -> p ^ "_beta_" ^ n) names) ["rec";"rect"] in
  emit "Export %s (%s)" owner (String.concat ", " exports);
  List.rev !cmds

let perform ~loc ~preview make =
  let open Vernactypes in
  typed_vernac { ignore_state with proof = Proof.Reject; prog = Prog.Read } (fun st ->
    let build () =
      let state = { prog = NeList.singleton st.prog; proof=None; opaque_access=() } in
      let cmds,after=make () in
      ignore (List.fold_left (Hit_declare.execute ~loc) state cmds);
      after ();
      if preview then Feedback.msg_notice (Pp.str (String.concat ".\n" cmds ^ ".")) in
    if preview then Vernacstate.System.protect build () else build ();
    no_state)
let loc s = Option.default (Loc.initial Loc.ToplevelInput) s.CAst.loc
(* Key by the checked carrier, so equal short names in different libraries
   cannot select one another's methods. Use the existing registry idiom. *)
open Names
let entries = Summary.ref ~name:"hottm-hit-presentations" Cmap.empty
let entry = Libobject.declare_object (Libobject.superglobal_object "HoTTM HIT presentation"
  ~cache:(fun (c,s) -> entries := Cmap.add c s !entries)
  ~subst:(Some (fun (subst,(c,s)) -> Mod_subst.subst_constant subst c,s))
  ~discharge:Option.make)
let constant path =
  match Nametab.locate (Libnames.qualid_of_string path) with
  | GlobRef.ConstRef c -> c
  | _ | exception Not_found -> fail ("Expected a declared carrier at " ^ path)
let run ~preview ~qualified input =
  let levels,(h,ps,sort,groups) = input.CAst.v in
  distinct levels;
  let universe=match sort with
    | Some (Ref v) when String.starts_with ~prefix:"Type@{" v ->
      let u=String.sub v 6 (String.length v-7) in
      if u <> "0" && not (List.mem u levels) then fail ("Undeclared carrier universe " ^ u ^ " on " ^ h);
      Some u
    | _ -> None in
  let index=match sort with
    | None | Some (Ref "Type") -> None
    | _ when Option.has_some universe -> None
    | Some (Pi([],i,Ref "Type")) -> Some i
    | _ -> fail "Expected a result sort Type or an indexed family I → Type." in
  let params=flat ps in
  let points,rest=match groups with
    | pts::xs -> pts,List.concat xs | [] -> [],[] in
  let point (n,t,a) =
    if a<>None || (index=None && snd (telescope ~check:false 0 t) <> app (Ref h) (vars params)) then
      fail ("Expected a point returning " ^ h ^ " at " ^ n ^ ". End the point group with ; before paths.");
    Point (n,t) in
  let pts=List.map point points in
  let carrier = app (Ref h) (vars params) in
  let ops d = List.map (fun (n,t,_) -> let bs,ty=telescope ~check:false 0 t in {n;bs;ty;dim=d}) in
  let graph_ops=ops 0 points @ ops 1 rest in
  let vertex = function Ref n | App(Ref n,_) -> List.mem_assoc n (List.map (fun (k,_,_)->k,()) points) | _ -> false in
  let graph = List.for_all (fun (_,t,_) -> match snd (telescope ~check:false 0 t) with
    | Eq(l,r) -> vertex l && vertex r | _ -> false) rest in
  let save ?(custom=false) s () =
    Hit_checked.validate ~preview ~qualified ~indexed:(index<>None) s;
    if not qualified then
      Lib.add_leaf (entry (constant (s.h ^ "_HIT." ^ s.h),(s,custom,index<>None))) in
  let recurs=List.exists (fun o -> List.exists (fun (_,t) -> occurs h t) o.bs) graph_ops in
  if graph && not recurs && index=None && rest<>[] then begin
    (try ignore (Nametab.locate (Libnames.qualid_of_string
      "HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid.FreeEqualityGroupoid"))
     with Not_found -> fail "Generating paths requires HoTTM.Foundation.FreeEqualityGroupoid.");
    Hit_declare.run ~preview ~qualified ~levels ~universe
      ~after:(save {h;params;ops=graph_ops})
      (CAst.map (fun _ -> make_signature h ps pts rest) input)
  end else perform ~loc:(loc input) ~preview (fun () ->
    if levels<>[] || Option.has_some universe then fail "Explicit declaration levels are available on graph signatures.";
    if qualified then fail "The qualified attribute requires a graph signature.";
    if Lib.sections_are_opened () then fail "Bind HIT parameters on the declaration, outside a section.";
    List.iter (fun (n,t,a) ->
      if snd (telescope ~check:false 0 t)=carrier then fail ("Separate point alternatives with | before " ^ n);
      if a<>None then fail ("Explicit :> annotations require a graph at " ^ n)) rest;
    List.iter (fun (_,t,_) -> ignore (telescope 0 t)) (points @ rest);
    let s=if index<>None then
        let ops=ops 0 points @ (if recurs then ops 1 rest else if List.length rest=3 then
          ops 1 (CList.firstn 2 rest) @ ops 2 (CList.skipn 2 rest) else
          List.concat (List.mapi (fun k f -> ops (k+1) [f]) rest)) in
        {h;params;ops}
      else if recurs || rest=[] then {h;params;ops=graph_ops} else
      analyse (h,ps,pts @ List.map (fun (n,t,_) -> Point(n,t)) rest) in
    scope s;
    distinct (public s);
    List.iter (fun n -> Declare.check_exists (Id.of_string n)) (public s);
    List.iter (fun group ->
      let dims=List.map (fun (n,_,_) -> (find s.ops n).dim) group in
      if not (List.for_all ((=) (List.hd dims)) dims) then
        fail "Alternatives in one group must have the same dimension. Separate groups with ;.") groups;
    match index with
    | _ when rest=[] ->
      (try ignore (Nametab.locate (Libnames.qualid_of_string "HoTTM.Foundation.Equality.refl"))
       with Not_found -> fail "Point computation laws require HoTTM.Foundation.Equality. Give an explicit arity for an ordinary family.");
      Hit_indexed.polynomial index s,save ~custom:true s
    | Some i when recurs -> Hit_indexed.recursive i s,save ~custom:true s
    | Some i -> Hit_indexed.faces i s,save ~custom:true s
    | None when recurs -> Hit_recursive.derive s,save ~custom:true s
    | None -> begin
      require (support ^ "Disc.cell");
      let d=(List.hd (List.rev s.ops)).dim in
      if d=3 && List.exists Hit_word.composite s.ops then begin
        require (support ^ "WordAlignment.top");
        let lower=derive {s with ops=List.filter (fun o -> o.dim<3) s.ops} in
        Hit_word.stage s lower,save ~custom:true s
      end else if d>2 then begin
        List.iter (fun o ->
          if o.dim>=2 then begin
            let check t=match t with
              | Ref n | App (Ref n,_) when List.exists (fun a -> a.n=n && a.dim+1=o.dim) s.ops -> ()
              | _ -> fail ("In " ^ o.n ^ ", use named boundaries throughout a tower above dimension two. Found " ^ show t) in
            let l,r=pair o.ty in check l; check r
          end) s.ops;
        require (support ^ "Alignment.advance");
        Hit_globular.stage s d,save ~custom:true s
      end else derive s,save s
    end)
type clauses = string * expr * (string * expr CAst.t) list
let define input = perform ~loc:(loc input) ~preview:false (fun () ->
  let fn,ty,clauses=input.CAst.v in
  valid fn;
  let unindex i d = match head d with
    | n,args when args<>[] && List.hd (List.rev args)=Ref i ->
      app (Ref n) (List.rev (List.tl (List.rev args)))
    | _ -> fail "Expected the bound index as the last carrier argument." in
  let indexed,dep,domain,target = match ty with
    | Pi([i],_,Pi([x],d,App(Ref p,[Ref j;Ref y]))) when i=j && x=y && i<>x ->
      true,true,unindex i d,Ref p
    | Pi([i],_,Pi([],d,y)) when not (occurs i y) -> true,false,unindex i d,y
    | Pi([],d,y) -> false,false,d,y
    | Pi([x],d,App(Ref p,[Ref y])) when x=y -> false,true,d,Ref p
    | _ -> fail "Expected X → Y or ∏ x : X, P x in Higher Definition." in
  let name,args=head domain in
  let c=constant name in
  let s,custom,family=match Cmap.find_opt c !entries with Some s -> s
    | None -> fail (name ^ " has no higher presentation metadata.") in
  if family<>indexed then fail ("Check the index binders of " ^ name);
  let reference n =
    let k=Constant.change_label c (Label.make n) in
    Libnames.string_of_qualid (Nametab.shortest_qualid_of_global (Environ.ids_of_named_context_val (Environ.named_context_val (Global.env ()))) (GlobRef.ConstRef k)) in
  if List.length args<>List.length s.params then fail ("Supply all parameters of " ^ name);
  let ps=List.map show args in
  let seen = ref Id.Set.empty in
  List.iter (fun (n,t) ->
    let error msg = CErrors.user_err ~loc:(loc t) (Pp.str (msg ^ n)) in
    if not (List.exists (fun o -> o.n=n) s.ops) then error "Unknown clause ";
    let id=Id.of_string n in
    if Id.Set.mem id !seen then error "Duplicate clause ";
    seen := Id.Set.add id !seen) clauses;
  let method_for o = match List.assoc_opt o.n clauses with
    | Some t -> show t.CAst.v | None -> fail ("Missing clause " ^ o.n) in
  let terms=List.map method_for s.ops in
  let names=fn :: List.concat_map (fun o ->
    (fn ^ "_beta_" ^ o.n) :: (if o.dim>=2 then [fn ^ "_image_" ^ o.n] else [])) s.ops in
  List.iter (fun n -> Declare.check_exists (Id.of_string n)) names;
  let pref=s.h ^ (if dep then "_rect" else "_rec") in
  let apply name ts=explicit (reference name) ps (show target::ts) in
  let rec check xs os ts = match os,ts with
    | o::os,t::ts ->
      let ys=xs @ [t] in
      (try let raw=Procq.parse_string (Procq.eoi_entry Procq.Constr.lconstr) (apply pref ys) in
           let e=Global.env () in ignore(Constrintern.interp_constr e (Evd.from_env e) raw)
       with exn when CErrors.noncritical exn ->
         CErrors.user_err ~loc:(loc (List.assoc o.n clauses)) Pp.(
           str (Printf.sprintf "%s clause %s cannot use %s. Check its type and orientation." fn o.n t)
           ++ fnl () ++ CErrors.print exn));
      check ys os ts
    | _ -> () in
  check [] s.ops terms;
  let cmds=ref [] in
  let emit pat=Printf.ksprintf (fun t -> cmds:=t::!cmds) pat in
  emit "Definition %s : %s := %s" fn (show ty) (apply pref terms);
  let take = "HoTTM.Mathematics.CellAttachment.Disc.left_endpoint" in
  List.iter (fun o ->
    (* Infer binder types from the checked scheme after substitution. Replaying
       raw names here would capture an unrelated module or section variable. *)
    let ctx=List.mapi (fun i _ ->
      let id = Namegen.next_ident_away (Id.of_string ("sf__x" ^ string_of_int i))
        (Environ.ids_of_named_context_val (Environ.named_context_val (Global.env ()))) in
      Id.to_string id,Ref "_") o.bs in
    let xs=ids ctx in
    let law=apply (pref ^ "_beta_" ^ o.n) (terms @ xs) in
    if custom then begin
      if o.dim>=2 then emit "Definition %s_image_%s %s := %s %s" fn o.n (bind ctx) take law;
      emit "Definition %s_beta_%s := %s" fn o.n (apply (pref ^ "_beta_" ^ o.n) terms)
    end else begin
    let ctor=explicit (reference o.n) ps xs in
    let lhs=match o.dim with
      | 0 -> call fn [ctor]
      | 1 -> call (if dep then "apd" else "ap") [fn;ctor]
      | _ -> let image=fn ^ "_image_" ^ o.n in
        emit "Definition %s %s := %s %s" image (bind ctx) take law;
        call image xs in
    emit "Definition %s_beta_%s %s : %s = %s := %s" fn o.n (bind ctx) lhs (call (method_for o) xs) law end) s.ops;
  List.rev !cmds,Fun.id)
