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

(* Keep the constructor itself, including its one-based position. A record
   field identifies the domain of a projection, not the result of a literal. *)
let branch_map = Summary.ref ~name:"hottm-constructor-data" Indmap.empty
let branch_object = Libobject.(declare_object (superglobal_object
  "HoTTM constructor data"
  ~cache:(fun (data,ctor) -> branch_map := Indmap.add data ctor !branch_map)
  ~subst:(Some (fun (s,(data,(ind,j))) ->
    Mod_subst.subst_ind s data,(Mod_subst.subst_ind s ind,j)))
  ~discharge:Option.make))

let register_branch data ctor = Lib.add_leaf (branch_object (data,ctor))
let branch data = Indmap.find_opt data !branch_map
let domain (ind,j) =
  Indmap.fold (fun data (owner,k) acc ->
    if j=k && Environ.QInd.equal (Global.env ()) ind owner then Some data else acc)
    !branch_map None

let projection q =
  try
    let c = Nametab.locate_constant q in
    Some (c, Structures.Structure.find_from_projection c)
  with Not_found -> None

(* Prefer the type owned by the named module. In sections and module
   aliases the qualifier can differ from the type name. A real projection
   still identifies the record there. For an unknown first label, look for
   a unique registered type accessible through that same qualifier. *)
let find_owner path field =
  let named id =
    try match Nametab.locate (Libnames.make_qualid path id) with
      | GlobRef.IndRef ind when is_owner ind -> Some (Structures.Structure.find ind)
      | _ -> None
    with Not_found -> None in
  let selected = try
    let parts = DirPath.repr path in
    match Nametab.locate (Libnames.make_qualid (DirPath.make (List.tl parts)) (List.hd parts)) with
    | GlobRef.ConstructRef ctor -> Option.map Structures.Structure.find (domain ctor)
    | _ -> None
    with Not_found -> None in
  match selected with
  | Some _ as owner -> owner
  | None ->
  match named (List.hd (DirPath.repr path)) with
  | Some _ as owner -> owner
  | None ->
    match projection (Libnames.make_qualid path field) with
    | Some (_, record) when is_owner record.name -> Some record
    | _ ->
      let candidates = Indmap.fold (fun ind _ acc ->
        let id = Label.to_id (MutInd.label (fst ind)) in
        match named id with
        | Some record when Ind.CanOrd.equal record.name ind -> record :: acc
        | _ -> acc) !owners [] in
      match candidates with [r] -> Some r | _ -> None

(* Rocq's [constr] entry parses an @ reference with its optional universe
   instance, stopping before any arguments. Give it a non-consuming view
   with that prefix in both forms. Only commit the tokens once we know this
   is a literal. Ordinary inferred applications then keep their own grammar. *)
let literal_head ~explicit =
  let parser_fun kw tokens =
    let open Gramlib.LStream in
    let peek k = peek_nth kw k tokens in
    let fail () = raise Gramlib.Stream.Failure in
    let rec last_field k =
      match peek k with
      | Tok.FIELD s -> (match peek (k+1) with
        | Tok.FIELD _ -> last_field (k+1)
        | _ when String.equal s "literal" -> ()
        | _ -> fail ())
      | _ -> fail () in
    (match peek 0 with Tok.IDENT _ -> last_field 1 | _ -> fail ());
    let start = count tokens and pos = ref (-1) in
    let view = from ~loc:(current_loc tokens) (fun _ ->
      let k = !pos in
      incr pos;
      if k < 0 then Some (Tok.KEYWORD "@", current_loc tokens)
      else let t = peek k in Some (t, get_loc (start+k) tokens)) in
    let head = Procq.Entry.parse_token_stream Procq.Constr.constr view in
    match head.CAst.v with
    | CAppExpl (((marker, _) as reference), []) ->
      let n = count view - 1 in
      (* For @ applications, inspect the final record after the arguments. *)
      if not explicit then begin
        if peek n <> Tok.KEYWORD "{|" then fail ();
        match peek (n+1) with
        | Tok.IDENT field when Option.has_some
            (find_owner (Libnames.qualid_path marker) (Id.of_string field)) -> ()
        | _ -> fail ()
      end;
      njunk kw n tokens;
      reference
    | _ -> fail ()
  in
  Procq.Entry.of_parser "HoTTM structure literal prefix" { parser_fun }

let qualify marker (name, value) =
  if not (Libnames.qualid_is_ident name) then
    CErrors.user_err ?loc:name.CAst.loc
      (Pp.str "Use an unqualified field name inside a structure-qualified literal.");
  let path = Libnames.qualid_path marker in
  Libnames.make_qualid ?loc:name.CAst.loc path (Libnames.qualid_basename name), value

(* Validate the entire assignment list before either expansion. Defer a
   diagnostic to elaboration so that Fail and interactive rollback work
   even for the first label. No supplied term is evaluated on this path. *)
let invalid_label : (unit, string, unit) Genarg.genarg_type =
  Genarg.create_arg "hottm_invalid_literal_label"

let () =
  GlobEnv.register_constr_interp0 invalid_label (fun ?loc ~poly:_ _ _ _ msg ->
    CErrors.user_err ?loc (Pp.str msg))

let validate marker (record : Structures.Structure.t) fields build =
  let open Structures.Structure in
  let stored = List.filter (fun p -> p.proj_true) record.projections in
  let fields = List.map (qualify marker) fields in
  let invalid q reason =
    let msg = Pp.(str reason ++ Libnames.pr_qualid q ++ str ". Stored fields: " ++
      prlist_with_sep pr_comma (fun p -> Name.print p.proj_name) stored ++ str ".") in
    let arg = Genarg.in_gen (Genarg.glbwit invalid_label) (Pp.string_of_ppcmds msg) in
    CAst.make ?loc:q.CAst.loc (CGenargGlob arg) in
  let env = Global.env () in
  let rec collect values = function
    | [] -> build stored fields values
    | (q,value)::rest ->
      match projection q with
      | Some (c,owner) when Environ.QInd.equal env record.name owner.name ->
        (* Record membership alone also admits defined projections. Match
           the actual constructor slot, including through a module alias. *)
        (match List.find_map (fun p -> Option.filter (Environ.QConstant.equal env c) p.proj_body) stored with
         | None -> invalid q "Unexpected field "
         | Some key when Cmap.mem key values -> invalid q "Repeated field "
         | Some key -> collect (Cmap.add key value values) rest)
      | _ -> invalid q "Unexpected field " in
  collect Cmap.empty fields

(* Rocq inserts fresh parameter holes for CRecord, even under a type cast.
   Supply the parameters to the actual constructor before it checks dependent
   fields. As for CRecord, omitted fields are record obligations. *)
let construct loc (marker, instance) (record : Structures.Structure.t) params stored _ values =
  if List.length params <> record.nparams then
    CErrors.user_err ~loc Pp.(Libnames.pr_qualid marker ++ str " expects " ++
      int record.nparams ++ str " structure parameters before the fields.");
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
  let selected = Option.default (record.name,1) (branch record.name) in
  let path = Nametab.path_of_global (GlobRef.ConstructRef selected) in
  let ctor = Libnames.qualid_of_path ?loc:marker.CAst.loc path in
  CAst.make ~loc (CAppExpl ((ctor, instance), params @ List.map argument stored))

let explicit_application args ((marker, _) as reference) _ loc =
  let ordinary () = CAst.make ~loc (CAppExpl (reference, args)) in
  match List.rev args with
  | { CAst.v = CRecord (((first, _) :: _) as fields) } :: rev_params
    when Libnames.qualid_is_ident first ->
    (match find_owner (Libnames.qualid_path marker) (Libnames.qualid_basename first) with
     | Some record -> validate marker record fields (construct loc reference record (List.rev rev_params))
     | None -> ordinary ())
  | _ -> ordinary ()

let () =
  let open Procq in
  let rule = Rule.(next (next (next (next stop
    (Symbol.nterm (literal_head ~explicit:false)))
    (Symbol.token (Tok.PKEYWORD "{|"))) (Symbol.nterm Constr.record_declaration))
    (Symbol.nterm Prim.bar_cbrace)) in
  let action () record _ ((marker, instance) as reference) loc =
    match record.CAst.v with
    | CRecord (((first,_)::_) as fields) ->
      let owner = find_owner (Libnames.qualid_path marker) (Libnames.qualid_basename first) in
      let r = Option.get owner in
      (* CRecord has no slot for a constructor instance. *)
      let build = match instance, branch r.name with
        | None, None -> (fun _ fields _ -> CAst.make ~loc (CRecord fields))
        | _ -> construct loc reference r (List.init r.nparams (fun _ -> CAst.make ~loc (CHole None))) in
      validate marker r fields build
    | _ -> assert false
  in
  grammar_extend Constr.term (Reuse (Some "0", [Production.make rule action]));
  (* Use the same precedence and argument grammar as Rocq's @ application. *)
  let explicit = Rule.(next (next (next stop
    (Symbol.token (Tok.PKEYWORD "@"))) (Symbol.nterm (literal_head ~explicit:true)))
    (Symbol.list0 Symbol.next)) in
  grammar_extend Constr.term (Reuse (Some "10", [Production.make explicit explicit_application]))
