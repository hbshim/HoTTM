(* Decompose one constructor layer. Reuse the checked Data and at_index
   telescopes, including their actual index equalities. Recursive slots
   stay in the original family. No induction hypothesis becomes data. *)
open Names
open Declarations

let fail s = CErrors.user_err (Pp.str s)
let path r = Libnames.string_of_path (Nametab.path_of_global r)
let owner r = let s=path r in String.sub s 0 (String.rindex s '.')
let words = String.concat " "
let names base n = List.init n (fun i -> "sf__" ^ base ^ string_of_int i)
let app f args = words (f::args)
let call f args = "(" ^ app f args ^ ")"
let proof s = "ltac2:(" ^ s ^ ")"
let exact t = "exact (" ^ t ^ ")"

type branch = { tag:string; fields:string list; data:string; index:string }

let branch ind indexed i name =
  let ctor=ind,i+1 in
  let data,index=match Branch_helpers.find ctor with
    | Some {data;pack=Some c;_} -> owner (GlobRef.IndRef data),owner (GlobRef.ConstRef c)
    | Some {pack=None;_} when indexed -> Branch_helpers.issue ctor "Unresolved index helpers"
    | _ -> match Structure_literal.domain ctor with
      | None -> Branch_helpers.issue ctor "Derive branches before decomposition"
      | Some d -> let ns=owner (GlobRef.IndRef d) in ns,ns in
  let _,_,_,_,_,analysis=Derive_inductive_predicates.analyze ~branch:true ~prod:true ctor in
  {tag="tag_" ^ Id.to_string name;fields=names "a" (List.length analysis.fields);data;index}

(* Peel one dependent pair at a time, leaving the final coordinate or
   path in the last binder. The final path is eliminated with its source
   fixed, so its target must still be a variable. *)
let peel value xs =
  let rec loop i here = function
    | [] -> "",[here]
    | x::rest ->
      let next="sf__rest" ^ string_of_int i in
      let more,coords=loop (i+1) next rest in
      "destruct " ^ here ^ " as [" ^ x ^ " " ^ next ^ "]; " ^ more,x::coords in
  loop 0 value xs

let dispatch intro f bs = match bs with
  | [] -> intro
  | _ -> intro ^ "; Control.dispatch [" ^
    String.concat "; " (List.map (fun b -> "(fun () => " ^ f b ^ ")") bs) ^ "]"

let commands ind target =
  let mib,mip=Global.lookup_inductive ind in
  if mib.mind_finite=CoFinite || Inductive.is_private (mib,mip) ||
     Option.has_some mip.mind_squashed then
    fail "Constructor decomposition needs an ordinary inductive with unrestricted elimination.";
  let n=mip.mind_nrealargs in
  let indexed=n>0 in
  let bs=Array.to_list (Array.mapi (branch ind indexed) mip.mind_consnames) in
  let params=names "p" mib.mind_nparams in
  let args=if indexed then params @ ["sf__j"] else params in
  let f="@" ^ path (GlobRef.IndRef ind) in
  let proj i= "sf__j" ^ String.concat "" (List.init i (fun _ -> ".2")) ^
    (if i=n-1 then "" else ".1") in
  let fiber=app f (params @ List.init n proj) in
  let prefix=if n<2 then "" else
    let split,is=peel "sf__j" (names "i" (n-1)) in
    split ^ "change " ^ call f (params @ is) ^ " in sf__v; " in
  let tagged=if bs=[] then [] else args in
  let def name xs = app ("Definition " ^ name) xs in
  let typ=app "D" tagged in
  let declare name x ty body = def name args ^ " (" ^ x ^ ") : " ^ ty ^ " := " ^ proof body in
  let v="sf__v : " ^ fiber and d="sf__d : " ^ typ in
  let slots b =
    if indexed then app ("@" ^ b.index ^ ".at_index") args
    else app ("@" ^ b.data ^ ".Data") params in
  let encode b =
    let payload=if indexed then
      List.fold_right (fun x t -> "(" ^ x ^ "," ^ t ^ ")") b.fields "refl _"
      else app ("@" ^ b.data ^ ".build") (params @ b.fields) in
    exact (b.tag ^ "," ^ payload) in
  let decode b =
    if indexed then exact (app ("@" ^ b.index ^ ".pack") (args @ ["sf__e"]))
    else exact (app ("@" ^ b.data ^ ".inject") (params @ ["sf__e"])) in
  let restore b =
    if indexed then
      let split,xs=peel "sf__e" b.fields in
      split ^ "elim " ^ List.hd (List.rev xs) ^ " using eq_dom_rect; exact (refl _)"
    else "destruct sf__e; exact (refl _)" in
  let cases="destruct sf__d as [sf__k sf__e]; destruct sf__k" in
  let patterns=match bs with
    | [] | [{fields=[];_}] -> ""
    | _ -> " as [" ^ String.concat " | " (List.map (fun b -> words b.fields) bs) ^ "]" in
  let on_v=prefix ^ "destruct sf__v" in
  let map=app "unpack" args and inverse=app "pack" args in
  ["Module " ^ target;
   "Inductive Tag : Type := " ^ words (List.map (fun b -> "| " ^ b.tag ^ " : Tag") bs);
   def "Payload" tagged ^ " (sf__t : Tag) := match sf__t return Type with " ^
     words (List.map (fun b -> "| " ^ b.tag ^ " => " ^ slots b) bs) ^ " end";
   def "D" tagged ^ " := ∑ sf__t, " ^ app "Payload" (tagged @ ["sf__t"]);
   declare "unpack" v typ (dispatch (on_v ^ patterns) encode bs);
   declare "pack" d fiber (dispatch cases decode bs);
   declare "unit" v ("sf__v = " ^ inverse ^ " (" ^ map ^ " sf__v)")
     (dispatch on_v (fun _ -> exact "refl _") bs);
   declare "counit" d (map ^ " (" ^ inverse ^ " sf__d) = sf__d") (dispatch cases restore bs);
   def "equiv" args ^ " : " ^ fiber ^ " ≃ " ^ typ ^
     " := quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := " ^
     map ^ "; inverse := " ^ inverse ^ "; unit := " ^ app "unit" args ^
     "; counit := " ^ app "counit" args ^ " |}";
   def "equality" args ^ " := ua " ^ call "equiv" args;
   "End " ^ target]

let generate q target =
  let open Vernactypes in
  typed_vernac {ignore_state with proof=Proof.Reject;prog=Prog.Read} (fun st ->
    if Lib.sections_are_opened () then fail "Derive decomposition outside sections.";
    let ind=Branch_helpers.ordinary q in
    let loc=Option.default (Loc.initial Loc.ToplevelInput) q.CAst.loc in
    let state=ref {prog=NeList.singleton st.prog;proof=None;opaque_access=()} in
    List.iter (fun text ->
      try Branch_helpers.execute ~loc state text
      with e when CErrors.noncritical e ->
        CErrors.user_err ~loc Pp.(str text ++ fnl () ++ CErrors.print e))
      (commands ind (Id.to_string target));
    no_state)
