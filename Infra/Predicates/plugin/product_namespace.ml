open Names
open Vernacexpr

let inductive decls = VernacSynPure (VernacInductive (Inductive_kw, decls))

let name_of_declaration decls =
  let (((_, (name, _)), _, _, _), _) = List.hd decls in
  name

(* Only change the parameters and receiver of a projection. Binders belonging
   to the field itself keep the argument conventions chosen by Rocq. *)
let projection_arguments reference =
  let ind = Globnames.destIndRef (Nametab.locate reference) in
  match Structures.Structure.find ind with
  | exception Not_found -> () (* Named constructor binders have no projections. *)
  | record ->
    let parameters = List.init record.nparams (fun _ -> Name.Anonymous, Glob_term.MaxImplicit) in
    let receiver = Name.Anonymous, Glob_term.Explicit in
    let set c =
      let gr = GlobRef.ConstRef c in
      let previous = Impargs.select_stronger_impargs (Impargs.implicits_of_global gr) in
      let field_args = CList.skipn_at_best (record.nparams + 1) previous in
      let binding status = Name.Anonymous, Impargs.binding_kind_of_status status in
      Impargs.set_implicits false gr [parameters @ (receiver :: List.map binding field_args)]
    in
    List.iter (fun p -> Option.iter set p.Structures.Structure.proj_body) record.projections

let classify decls =
  Vernacextend.VtSideff ([(name_of_declaration decls).CAst.v], Vernacextend.VtNow)

let declare atts decls =
  let name = name_of_declaration decls in
  let loc = name.CAst.loc in
  if Lib.sections_are_opened () then
    CErrors.user_err ?loc (Pp.str "Prod Inductive opens a structure module. Move the declaration outside the section and bind its parameters on the declaration.");
  let reference = Libnames.qualid_of_ident ?loc name.v in
  (* Like Rocq's Load, save the syntax state after each generated command.
     Module opening and closing change the path used to register globals.
     Interpretation must see the corresponding path even during STM replay. *)
  let stage ?(attrs=[]) ?(after=fun () -> ()) expr =
    let command = CAst.make ?loc { control = []; attrs; expr } in
    let entry = Synterp.synterp_control ~intern:Vernacinterp.fs_intern command in
    let syntax = Vernacstate.Synterp.freeze () in
    fun state ->
      Vernacstate.Synterp.unfreeze syntax;
      let cmd = Vernacentries.translate_vernac ?loc ~atts:entry.v.attrs entry.v.expr in
      let state, () = Vernactypes.run cmd state in
      after ();
      state
  in
  let begin_owner = stage (VernacSynterp (VernacDefineModule (None, name, [], Declaremods.Check [], []))) in
  let fields = stage ~attrs:atts (inductive decls) ~after:(fun () ->
    Derive_predicates.derive ~structure:true Predicate reference;
    projection_arguments reference) in
  let end_owner = stage (VernacSynterp (VernacEndSegment name)) in
  let export cats filter =
    stage (VernacSynterp (VernacImport ((Lib.Export, cats), [reference, filter]))) in
  let short_type = export None (ImportNames [reference, false]) in
  let coercions = export (Some { negative = false; import_cats = [CAst.make "coercions"] }) ImportAll in
  let outer = Vernacstate.Synterp.freeze () in
  let open Vernactypes in
  typed_vernac { ignore_state with proof = Proof.Reject; prog = Prog.Read } (fun st ->
    (* An existing absolute term name would mask the short export. The
       generated Module/End push and pop their own obligation frame. *)
    Declare.check_exists name.v;
    let state = { prog = NeList.singleton st.prog; proof = None; opaque_access = () } in
    Fun.protect ~finally:(fun () -> Vernacstate.Synterp.unfreeze outer) (fun () ->
      ignore (state |> begin_owner |> fields |> end_owner |> short_type |> coercions));
    no_state)
