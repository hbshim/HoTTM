(* Generate Rocq declarations from the directional data of Cohen, Crance
   and Mahboubi's Trocq (Inria and MERCE, LGPL-3.0). This is a standalone
   build-time program. All outputs are ordinary checked Gallina. *)
open Printf
open Trocq_class

let line fmt = kprintf print_endline fmt
let fields = function
  | Zero -> []
  | One -> ["map"]
  | Into -> ["map";"map_in_R"]
  | Out -> ["map";"R_in_map"]
  | Both -> ["map";"map_in_R";"R_in_map"]
  | Coherent -> ["map";"map_in_R";"R_in_map";"R_in_mapK"]

let dual = function
  | "map" -> "comap" | "map_in_R" -> "comap_in_R"
  | "R_in_map" -> "R_in_comap" | "R_in_mapK" -> "R_in_comapK"
  | _ -> assert false

let relation ((m,n) as c) =
  line "Module %s." (param c);
  (* The original generated records are invariant. A cumulative Rel lets
     reverse, its zero witness and Param01_paths acquire different levels
     in the open division computation in ArithmeticTransfer.v. *)
  line "Local Unset Polymorphic Inductive Cumulativity.";
  line "#[projections(primitive)] Record Rel@{u} (A B : Type@{u}) := BuildRel {";
  line "  R : A -> B -> Type@{u};";
  line "  covariant : @Map%s.Has@{u} A B R;" (string m);
  line "  contravariant : @Map%s.Has@{u} B A (@sym_rel@{u} A B R) }." (string n);
  let projection reverse d field =
    let name = if reverse then dual field else field in
    let args = if reverse then "B A (sym_rel (R A B P)) (contravariant A B P)"
      else "A B (R A B P) (covariant A B P)" in
    line "Definition %s@{u} (A B : Type@{u}) (P : Rel@{u} A B) := @Map%s.%s@{u} %s."
      name (string d) field args in
  List.iter (projection false m) (fields m);
  List.iter (projection true n) (fields n);
  line "End %s." (param c)

let forget_map m n =
  let args = List.map (fun f -> sprintf "(@Map%s.%s@{u} A B R src)" (string m) f) (fields n) in
  line "Definition forgetMap%s%s@{u} (A B : Type@{u}) (R : A -> B -> Type@{u}) (src : @Map%s.Has A B R) : @Map%s.Has A B R := @Map%s.BuildHas A B R %s."
    (string m) (string n) (string m) (string n) (string n) (String.concat " " args);
  line "Coercion forgetMap%s%s : Map%s.Has >-> Map%s.Has." (string m) (string n) (string m) (string n)

let forget ((m,n) as src) ((p,q) as dst) =
  let name = sprintf "forget_%s_%s" (suffix src) (suffix dst) in
  let project field = sprintf "(%s.%s A B src)" (param src) field in
  let lower a b args field = if a=b then project field else
    sprintf "(forgetMap%s%s %s _ %s)" (string a) (string b) args (project field) in
  line "Definition %s@{u} (A B : Type@{u}) (src : %s.Rel@{u} A B) : %s.Rel@{u} A B :="
    name (param src) (param dst);
  line "  @%s.BuildRel A B %s %s %s." (param dst) (project "R")
    (lower m p "A B" "covariant") (lower n q "B A" "contravariant");
  line "Coercion %s : %s.Rel >-> %s.Rel." name (param src) (param dst)

let hierarchy () =
  List.iter relation all;
  List.iter (fun m -> List.iter (forget_map m) (weaker m)) levels;
  List.iter (fun ((m,n) as src) ->
    List.iter (fun p -> forget src (p,n)) (weaker m);
    List.iter (fun q -> forget src (m,q)) (weaker n)) all

let identities () =
  List.iter (fun ((m,n) as c) ->
    let p = param c and q = param (n,m) in
    line "Definition id_%s@{u} (A : Type@{u}) : %s.Rel@{u} A A :=" p p;
    line "  @%s.BuildRel A A (@Equality.eq@{u} A) (@id_Map%s A) (@id_Map%s_sym A)."
      p (string m) (string n);
    line "Definition %s_sym@{u} (A B : Type@{u}) (P : %s.Rel@{u} A B) : %s.Rel@{u} B A :=" p p q;
    line "  @%s.BuildRel B A (sym_rel (%s.R A B P)) (%s.contravariant A B P) (%s.covariant A B P)."
      q p p p) all

(* Pair two unilateral witnesses. The reverse proof takes indices in the
   opposite order. flip_arguments and eq_Map transport the evidence, including
   its section when present, to the original order. *)
let functions dependent ((m,n) as c) =
  let d = domain dependent c in
  let kind = if dependent then "forall" else "arrow" in
  let ext a = if strong a then "_ext" else "" in
  let fn = param c ^ "_" ^ kind ^ (if strong m || strong n then "_ext" else "") in
  line "Definition %s@{i j k +}" fn;
  if strong m || strong n then line "  (ext : funext_rule@{i j k})";
  if m=Coherent || n=Coherent then
    line "  (outer : funext_rule@{i k k}) (beta : funext_beta_rule@{i j k} ext)";
  line "  (A A' : Type@{i}) (AR : %s.Rel@{i} A A')" (param d);
  if dependent then (
    line "  (B : A -> Type@{j}) (B' : A' -> Type@{j})";
    line "  (BR : forall a a', %s.R A A' AR a a' -> %s.Rel@{j} (B a) (B' a'))" (param d) (param c))
  else line "  (B B' : Type@{j}) (BR : %s.Rel@{j} B B')" (param c);
  let first,second,fiber,back = if dependent then
    "(forall a, B a)", "(forall a', B' a')", "(fun a a' r => BR a a' r)",
    sprintf "(fun a' a r => %s_sym _ _ (BR a a' r))" (param c)
    else "(A -> B)", "(A' -> B')", "BR", sprintf "(%s_sym B B' BR)" (param c) in
  let evidence a = if a=Coherent then "ext outer beta" else if strong a then "ext" else "" in
  let forward = "A A' AR B B' " ^ fiber in
  let reverse = sprintf "A' A (%s_sym A A' AR) B' B %s" (param d) back in
  let map level args = sprintf "(@Map%s_%s%s %s %s)" (string level) kind (ext level) args (evidence level) in
  let pointwise = if dependent then "(BR a a' r)" else "BR" in
  line "  : %s.Rel@{k} %s %s :=" (param c) first second;
  line "  @%s.BuildRel@{k} %s %s (@R_%s %s)" (param c) first second kind forward;
  line "    %s" (map m forward);
  line "    (@eq_Map%s@{k} %s %s (sym_rel (@R_%s %s)) (@R_%s %s)" (string n) second first kind forward kind reverse;
  line "      (fun f' f => flip_arguments@{i k} A A' (fun a a' => forall r : %s.R A A' AR a a',"
    (param d);
  line "        %s.R _ _ %s (f a) (f' a')))" (param c) pointwise;
  line "      %s)." (map n reverse)

let low = [Zero; One; Into]
let directions f = List.iter (fun a -> List.iter (fun b -> f (a,b)) low) low

let sort_map prop reverse m c =
  let sort, binders, ty, rel = if prop then "Prop","","Prop",param c ^ ".Rel"
    else "Type","@{i j | i < j}","Type@{i}",param c ^ ".Rel@{i}" in
  let relation = if reverse then (if prop then "(sym_rel " else "(sym_rel@{j} ") ^ rel ^ ")" else rel in
  line "Definition Map%s_%s%s%s%s :=" (string m) sort (if reverse then "_sym" else "") (suffix c) binders;
  line "  @Map%s.BuildHas%s %s %s %s%s%s." (string m) (if prop then "" else "@{j}") ty ty relation
    (if m=Zero then "" else " (fun A => A)")
    (if m<>Into then "" else
       sprintf " (fun A B p => @Equality.transport%s %s (%s A) A B p (id_%s%s A))"
         (if prop then "" else "@{j}") ty relation (param c) (if prop then "" else "@{i}"))

let sort_relation ((m,n) as c) r =
  let uses_code = strong m || strong n in
  let uses_section = m=Coherent || n=Coherent in
  let field reverse a =
    let args = if a=Coherent then " code section" else if strong a then " code" else "@{i j}" in
    sprintf "(Map%s_Type%s%s%s)" (string a) (if reverse then "_sym" else "") (suffix r) args in
  line "Definition %s_Type%s@{i j +}" (param c) (suffix r);
  if uses_code then line "  (code : relation_type_eq@{i j})";
  if uses_section then line "  (section : relation_transport_section@{i j} code)";
  line "  := @%s.BuildRel@{j} Type@{i} Type@{i} %s.Rel@{i} %s %s."
    (param c) (param r) (field false m) (field true n)

let sorts prop =
  List.iter (fun c -> List.iter (fun d ->
    sort_map prop false d c; sort_map prop true d c) low) all;
  if not prop then List.iter (fun ((m,n) as c) ->
    if strong m || strong n then sort_relation c (Coherent,Coherent)
    else List.iter (sort_relation c) all) all

let dispatch c =
  line "Definition P%s_Type@{i j | i < j} (p q : map_class) : %s.Rel@{j} Type@{i} Type@{i} :="
    (param c) (param c);
  line "  match p, q with";
  List.iter (fun ((m,n) as r) ->
    line "  | map%s, map%s => %s_Type%s@{i j}" (string m) (string n) (param c) (suffix r)) all;
  line "  end."

let () = match Sys.argv.(1) with
  | "hierarchy" -> hierarchy ()
  | "identities" -> identities ()
  | "arrow" -> List.iter (functions false) all
  | "forall" -> List.iter (functions true) all
  | "Type" -> sorts false
  | "Prop" -> sorts true
  | "dispatch" -> directions dispatch
  | _ -> invalid_arg "Unknown Trocq declaration family"
