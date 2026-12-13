(* Recover and register the equivalence underlying a transparent univalent equality. *)
open Names

(* A fresh copy of precisely the theorem's ordered universe context, including
   levels used only by its proof and the names of explicit universe binders. *)
let instantiate env = function
  | Declarations.Monomorphic ->
    env, UVars.Instance.empty, UState.Monomorphic_entry Univ.ContextSet.empty
  | Declarations.Polymorphic ctx ->
    let instance, (_, constraints) = UnivGen.fresh_instance ctx in
    let context = UVars.UContext.make (UVars.AbstractContext.names ctx) (instance, constraints) in
    Environ.push_context context env, instance, UState.Polymorphic_entry context

let extract env ty proof =
  let binders, _ = Reduction.whd_decompose_prod_decls env ty in
  let env = Environ.push_rel_context binders env in
  let args = Context.Rel.instance Constr.mkRel 0 binders in
  let applied = Reduction.beta_appvect (Vars.lift (List.length binders) proof) args in
  let head, args = Constr.decompose_app (Reduction.whd_all env applied) in
  let ua = Nametab.locate_constant (Libnames.qualid_of_string "HoTTM.Foundation.Equivalence.ua") in
  match Constr.kind head, args with
  | Constr.Const (c, _), [|_; _; equiv|] when Environ.QConstant.equal env c ua ->
    Term.it_mkLambda_or_LetIn equiv binders
  | _ -> CErrors.user_err Pp.(str "The equality must reduce to HoTTM ua under its parameters.")

let companion_name id = Nameops.add_suffix id "_equiv"

let derive ?loc ?local = function
  | GlobRef.ConstRef path ->
    if not (ModPath.equal (Constant.modpath path) (Global.current_modpath ())) then
      CErrors.user_err ?loc Pp.(str "Derive the companion in the equality's module.");
    let name = companion_name (Label.to_id (Constant.label path)) in
    Declare.check_exists name;
    let decl = Global.lookup_constant path in
    let proof = match decl.const_body with
      | Declarations.Def body -> body
      | _ -> CErrors.user_err ?loc Pp.(str "A companion requires a transparent equality closed with Defined.") in
    let env, instance, universes = instantiate (Global.env ()) decl.const_universes in
    let subst = Vars.subst_instance_constr instance in
    let equiv = extract env (subst decl.const_type) (subst proof) in
    let using = Context.Named.to_vars decl.const_hyps in
    let entry = Declare.definition_entry ~using ~univs:(universes, UnivNames.empty_binders) equiv in
    let companion = Declare.declare_constant ?loc ?local ~name ~kind:Decls.(IsDefinition Definition)
      (Declare.DefinitionEntry entry) in
    let implicits = Impargs.implicits_of_global (GlobRef.ConstRef path) in
    let bindings (_, args) = List.map (fun arg -> Name.Anonymous, Impargs.binding_kind_of_status arg) args in
    Impargs.set_implicits false (GlobRef.ConstRef companion) (List.map bindings implicits);
    Trocq_companion_registry.register path companion;
    Declare.definition_message (Label.to_id (Constant.label companion))
  | _ -> CErrors.user_err ?loc Pp.(str "Expected a named type equality.")
