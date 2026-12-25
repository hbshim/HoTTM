(* Represent the parameters, points and equality constructors of a higher inductive signature. *)
(* Names are resolved after the whole signature has been parsed. An application
   spine is also used for bare names, so parentheses have no semantic effect. *)
type expr =
  | Ref of string
  | App of expr * expr list
  | Pi of string list * expr * expr
  | Eq of expr * expr
  | Inverse of expr
  | Concat of expr * expr

type constructor = Point of string * expr | Path of string * expr * expr
type signature = string * (string list * expr) list * constructor list

let app head = function [] -> head | args -> App (head, args)

(* A head delimiter reaches the path operands, just as the Arguments scopes of
   Eq.inv and Eq.concat do. A whole-expression delimiter also crosses an application. *)
let rec equality_scope ~whole = function
  | Inverse p -> app (Ref "HoTTM.Foundation.Equality.Eq.inv") [equality_scope ~whole p]
  | Concat (p,q) -> app (Ref "HoTTM.Foundation.Equality.Eq.concat")
      [equality_scope ~whole p; equality_scope ~whole q]
  | App (h,args) when whole -> app (equality_scope ~whole h) (List.map (equality_scope ~whole) args)
  | Pi (ns,a,b) when whole -> Pi (ns,equality_scope ~whole a,equality_scope ~whole b)
  | Eq (a,b) when whole -> Eq (equality_scope ~whole a,equality_scope ~whole b)
  | t -> t

let scoped ~loc ~whole scope term =
  if Names.Id.to_string scope = "eq" then equality_scope ~whole term
  else CErrors.user_err ~loc (Pp.str "Path notation in a HIT signature uses the eq scope.")

let make_signature name parameters points paths =
  let arguments = List.concat_map (fun (names, _) ->
    List.map (fun parameter -> Ref parameter) names) parameters in
  let carrier = app (Ref name) arguments in
  let path (label, ty, annotation) =
    Path (label, ty, Option.default carrier annotation) in
  name, parameters, points @ List.map path paths

let rec show = function
  | Concat (p,q) -> "(" ^ show p ^ " · " ^ show q ^ ")"
  | Inverse p -> "(" ^ show p ^ ")⁻¹"
  | Ref s -> s
  | App (f, xs) -> "(" ^ String.concat " " (show f :: List.map show xs) ^ ")"
  | Pi ([], a, b) -> "(" ^ show a ^ " → " ^ show b ^ ")"
  | Pi (ns, a, b) -> "(forall " ^ String.concat " " ns ^ " : " ^ show a ^ ", " ^ show b ^ ")"
  | Eq (a,b) -> "(" ^ show a ^ " = " ^ show b ^ ")"

let binding (ns,t) = "(" ^ String.concat " " ns ^ " : " ^ show t ^ ")"
type field = string * expr * expr option
type presentation = string * (string list * expr) list * expr option * field list list

let group = function
  | [x] -> x
  | xs -> "| " ^ String.concat " | " xs
let present (n,ps,sort,groups) =
  let annotation tag = function None -> "" | Some t -> tag ^ show t in
  let field (k,t,a) = k ^ " : " ^ show t ^ annotation " :> " a in
  String.concat " " (n :: List.map binding ps) ^ annotation " : " sort ^ " :=\n  " ^
  String.concat ";\n  " (List.map (fun xs -> group (List.map field xs)) groups)
let describe (n,ps,cs) =
  let pts,paths=List.partition_map (function
    | Point (k,t) -> Either.Left (k,t,None)
    | Path (k,t,a) -> Either.Right [k,t,Some a]) cs in
  present (n,ps,None,pts::paths)
