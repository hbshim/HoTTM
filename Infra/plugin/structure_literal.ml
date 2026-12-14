(* The public syntax sugars Rocq's record expression. Only field labels in the
   current literal change; values, nested literals and holes use Rocq's parser. *)
open Names
open Constrexpr

let owners = Summary.ref ~name:"hottm-literal-owners" Indset.empty
let owner_object =
  Libobject.declare_object (Libobject.superglobal_object_nodischarge "HoTTM literal owner"
    ~cache:(fun ind -> owners := Indset.add ind !owners)
    ~subst:(Some (fun (s, ind) -> Mod_subst.subst_ind s ind)))

let is_owner ind = Indset.mem ind !owners
let register ind = Lib.add_leaf (owner_object ind)

let owner_ahead =
  let parser_fun kw tokens =
    let peek k = Gramlib.LStream.peek_nth kw k tokens in
    let fail () = raise Gramlib.Stream.Failure in
    let rec fields rev k =
      match peek k with
      | Tok.FIELD "literal" when peek (k + 1) = Tok.KEYWORD "{|" ->
        let path = DirPath.make rev in
        (* A projected field identifies its owner even through a module alias. *)
        (match peek (k + 2) with
         | Tok.IDENT field ->
           let q = Libnames.make_qualid path (Id.of_string field) in
           (try match Nametab.locate q with
            | GlobRef.ConstRef c when is_owner (Structures.Structure.find_from_projection c).name -> ()
            | _ -> fail ()
            with Not_found -> fail ())
         | _ -> fail ())
      | Tok.FIELD s -> fields (Id.of_string s :: rev) (k + 1)
      | _ -> fail ()
    in
    match peek 0 with Tok.IDENT s -> fields [Id.of_string s] 1 | _ -> fail ()
  in
  Procq.Entry.of_parser "HoTTM structure literal prefix" { parser_fun }

let qualify loc marker record =
  let owner = Libnames.qualid_path marker in
  let field (name, value) =
    let name = if Libnames.qualid_is_ident name then
      Libnames.make_qualid ?loc:name.CAst.loc owner (Libnames.qualid_basename name)
    else CErrors.user_err ?loc:name.CAst.loc
      (Pp.str "Use an unqualified field name inside a structure-qualified literal.") in
    name, value
  in
  match record.CAst.v with
  | CRecord fields -> CAst.make ~loc (CRecord (List.map field fields))
  | _ -> assert false

let () =
  let open Procq in
  let rule = Rule.(next (next (next (next (next stop
    (Symbol.nterm owner_ahead)) (Symbol.nterm Prim.qualid))
    (Symbol.token (Tok.PKEYWORD "{|"))) (Symbol.nterm Constr.record_declaration))
    (Symbol.nterm Prim.bar_cbrace)) in
  let action () record _ marker () loc = qualify loc marker record in
  grammar_extend Constr.term (Reuse (Some "0", [Production.make rule action]))

