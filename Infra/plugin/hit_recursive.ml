(* Positive recursive arguments for which the displayed algebra can be
   derived from labelled or joint descent, contraction or propositional truncation.
   Selection uses the checked incidence pattern, never the public names. *)
open Hit_syntax
open Hit_plan

let derive s =
  let carrier=app (Ref s.h) (vars s.params) in
  let external_data t = not (List.exists (fun n -> occurs n t) (s.h :: names s)) in
  let unsupported () = fail ("Unsupported recursion in " ^ s.h ^
    ". Expected a line from the base to its input, a based loop with one or two recursive inputs, a unary operation identified with its input, or a path between arbitrary inputs.") in
  let build family args h ops point recursor rec_laws eliminator dep_laws =
    let ref n = support ^ family ^ "." ^ n in
    require (ref h);
    let alias n k = define s n (explicit (ref k) args []) in
    let methods mode scheme laws =
      let p=s.h ^ "_" ^ mode in
      alias p scheme :: strict_point s mode point ::
        List.map (fun (o,k) -> alias (p ^ "_beta_" ^ o.n) k) laws in
    owner s (alias s.h h :: List.map (fun (o,k) -> alias o.n k) ops @
      methods "rec" recursor rec_laws @ methods "rect" eliminator dep_laws) in
  match level s 0,level s 1 with
  | [b],[p] when b.bs=[] && p.ty=Eq(Ref b.n,Ref b.n) ->
    (match p.bs with
     | [_,x] when x=carrier ->
       build "Descent" [] "unlabelled" [b,"root";p,"loop"] b
         "map" [p,"map_beta"] "simple" [p,"simple_beta"]
     | [_,x;_,y] when x=carrier && y=carrier ->
       build "Joint" [] "C" [b,"b";p,"edge"] b
         "run" [p,"beta_run"] "section" [p,"beta_edge"]
     | [_,a;_,x] when x=carrier && external_data a ->
       build "Descent" [show a] "C" [b,"b";p,"turn"] b
         "run" [p,"beta_run"] "section" [p,"beta_turn"]
     | _ -> unsupported ())
  | [b],[p] when b.bs=[] ->
    (match p.bs with
     | [x,t] when t=carrier && p.ty=Eq(Ref b.n,Ref x) ->
       build "Contraction" [] "C" [b,"base";p,"line"] b
         "run" [p,"beta_run"] "section" [p,"beta_line"]
     | _ -> unsupported ())
  | [b;f],[p] when b.bs=[] ->
    (match f.bs,p.bs with
     | [_,a],[x,t] when a=carrier && t=carrier && p.ty=Eq(app (Ref f.n) [Ref x],Ref x) ->
       build "Tower" [] "Tower" [b,"origin";f,"step";p,"seam"] b
         "recurse" [f,"run_step";p,"run_seam"] "eliminate" [f,"beta_step";p,"beta_seam"]
     | _ -> unsupported ())
  | [b],[p] ->
    (match b.bs,p.bs with
     | [_,a],[x,t;y,u] when external_data a && t=carrier && u=carrier && p.ty=Eq(Ref x,Ref y) ->
       let plain k = define s k in
       let args=[show a] in
       let alias n k = plain n (explicit (support ^ "Collapse." ^ k) args []) in
       require (support ^ "Collapse.squash");
       let methods mode r law =
         let pref=s.h ^ "_" ^ mode in
         [alias pref r; strict_point s mode b; alias (pref ^ "_beta_" ^ p.n) law] in
       owner s ([plain s.h (explicit "PropTrunc" args []);plain b.n (explicit "ptr" args []);
         alias p.n "squash"] @ methods "rect" "induction" "beta_squash" @ methods "rec" "run" "beta_run_squash")
     | _ -> unsupported ())
  | _ -> unsupported ()
