(* Both literal forms use Rocq's record parser and the same registered projections. *)
open Names
open Constrexpr

(* Both forms admit literals. Only Prod Inductive changes the argument
   convention for subsequent standalone derivations. Keep its existing
   library object tag and payload when loading compiled structures. *)
type origin = Prod | Explicit
let owners = Summary.ref ~name:"hottm-literal-owners" Indmap.empty
let owner_object name origin =
  Libobject.declare_object (Libobject.superglobal_object name
    ~cache:(fun ind -> owners := Indmap.add ind origin !owners)
    ~subst:(Some (fun (s, ind) -> Mod_subst.subst_ind s ind))
    ~discharge:Option.make)

let prod_owner = owner_object "HoTTM literal owner" Prod
let explicit_owner = owner_object "HoTTM explicit literal owner" Explicit
let is_owner ind = Indmap.mem ind !owners
let is_prod ind = Indmap.find_opt ind !owners = Some Prod

let register origin ind =
  if not (is_owner ind) then
    let owner = match origin with Prod -> prod_owner | Explicit -> explicit_owner in
    Lib.add_leaf (owner ind)

let projection q =
  try
    let c = Nametab.locate_constant q in
    Some (c, Structures.Structure.find_from_projection c)
  with Not_found -> None

(* The first projection identifies the structure even through a module alias. *)
let find_owner path field =
  match projection (Libnames.make_qualid path field) with
  | Some (_, record) when is_owner record.name -> Some record
  | _ -> None

(* Only the inferred form has a field label immediately after the marker.
   For @ applications, inspect the final record after parsing the arguments.
   Leave universe-annotated references to Rocq's ordinary application rule. *)
let literal_ahead ~explicit =
  let parser_fun kw tokens =
    let peek k = Gramlib.LStream.peek_nth kw k tokens in
    let fail () = raise Gramlib.Stream.Failure in
    let rec fields rev k =
      match peek k with
      | Tok.FIELD s -> fields (s :: rev) (k + 1)
      | next -> rev, next, k
    in
    let head = match peek 0 with Tok.IDENT s -> s | _ -> fail () in
    match fields [head] 1 with
    | "literal" :: (_ :: _), next, _ when explicit && next <> Tok.KEYWORD "@{" -> ()
    | "literal" :: (_ :: _ as path), Tok.KEYWORD "{|", k ->
      let path = DirPath.make (List.map Id.of_string path) in
      (match peek (k + 1) with
       | Tok.IDENT field when Option.has_some (find_owner path (Id.of_string field)) -> ()
       | _ -> fail ())
    | _ -> fail ()
  in
  Procq.Entry.of_parser "HoTTM structure literal prefix" { parser_fun }

let qualify marker (name, value) =
  if not (Libnames.qualid_is_ident name) then
    CErrors.user_err ?loc:name.CAst.loc
      (Pp.str "Use an unqualified field name inside a structure-qualified literal.");
  let path = Libnames.qualid_path marker in
  Libnames.make_qualid ?loc:name.CAst.loc path (Libnames.qualid_basename name), value

(* Rocq inserts fresh parameter holes for CRecord, even under a type cast.
   Supply the parameters to the actual constructor before it checks dependent
   fields. As for CRecord, omitted fields are record obligations. *)
let construct loc marker (record : Structures.Structure.t) params fields =
  if List.length params <> record.nparams then
    CErrors.user_err ~loc Pp.(Libnames.pr_qualid marker ++ str " expects " ++
      int record.nparams ++ str " structure parameters before the fields.");
  let add values field =
    let q, value = qualify marker field in
    let error msg =
      CErrors.user_err ?loc:q.CAst.loc Pp.(str msg ++ Libnames.pr_qualid q ++ str ".") in
    match projection q with
    | Some (c, owner) when Environ.QInd.equal (Global.env ()) record.name owner.name ->
      if Cmap.mem c values then error "Repeated field ";
      Cmap.add c value values
    | _ -> error "Unexpected field "
  in
  let values = List.fold_left add Cmap.empty fields in
  let argument p =
    match p.Structures.Structure.proj_body with
    | None -> CErrors.user_err ~loc (Pp.str "This record contains anonymous fields.")
    | Some fieldname ->
      match Cmap.find_opt fieldname values with
      | Some value -> value
      | None ->
        let open Evar_kinds in
        let hole = { default_question_mark with
          qm_obligation = Define (not (Program.get_proofs_transparency ()));
          qm_record_field = Some {fieldname; recordname = record.name} } in
        CAst.make ~loc (CHole (Some (GQuestionMark hole)))
  in
  let path = Nametab.path_of_global (GlobRef.ConstructRef (record.name, 1)) in
  let ctor = Libnames.qualid_of_path ?loc:marker.CAst.loc path in
  let stored = List.filter (fun p -> p.Structures.Structure.proj_true) record.projections in
  CAst.make ~loc (CAppExpl ((ctor, None), params @ List.map argument stored))

let explicit_application args marker () _ loc =
  let ordinary () = CAst.make ~loc (CAppExpl ((marker, None), args)) in
  match List.rev args with
  | { CAst.v = CRecord (((first, _) :: _) as fields) } :: rev_params
    when Libnames.qualid_is_ident first ->
    (match find_owner (Libnames.qualid_path marker) (Libnames.qualid_basename first) with
     | Some record -> construct loc marker record (List.rev rev_params) fields
     | None -> ordinary ())
  | _ -> ordinary ()

let () =
  let open Procq in
  let rule = Rule.(next (next (next (next (next stop
    (Symbol.nterm (literal_ahead ~explicit:false))) (Symbol.nterm Prim.qualid))
    (Symbol.token (Tok.PKEYWORD "{|"))) (Symbol.nterm Constr.record_declaration))
    (Symbol.nterm Prim.bar_cbrace)) in
  let action () record _ marker () loc =
    match record.CAst.v with
    | CRecord fields -> CAst.make ~loc (CRecord (List.map (qualify marker) fields))
    | _ -> assert false
  in
  grammar_extend Constr.term (Reuse (Some "0", [Production.make rule action]));
  (* Use the same precedence and argument grammar as Rocq's @ application. *)
  let explicit = Rule.(next (next (next (next stop
    (Symbol.token (Tok.PKEYWORD "@"))) (Symbol.nterm (literal_ahead ~explicit:true)))
    (Symbol.nterm Prim.qualid)) (Symbol.list0 Symbol.next)) in
  grammar_extend Constr.term (Reuse (Some "10", [Production.make explicit explicit_application]))
