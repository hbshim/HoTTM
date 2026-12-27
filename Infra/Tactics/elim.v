(** Eliminate a free equality groupoid element with the appropriate groupoid eliminator, or use the explicitly supplied rule. *)
From Ltac2 Require Import Ltac2.
From HoTTM.Infra.Tactics Require TacticEnv.

Local Ltac2 path owner name := [@HoTTM; @Foundation; @FreeEqualityGroupoid; owner; name].

Local Ltac2 belongs t owner name :=
  match Env.get (path owner name) with
  | Some r => Option.is_some (TacticEnv.application r t)
  | None => false
  end.

Local Ltac2 rec default_rule ty :=
  if belongs ty @FreeEqualityGroupoidRel @FreeEqualityGroupoidRel then
    Some (path @FreeEqualityGroupoidRel @FreeEqualityGroupoidRel_rect)
  else if belongs ty @FreeEqualityGroupoid @FreeEqualityGroupoid then
    Some (path @FreeEqualityGroupoid @FreeEqualityGroupoid_rect)
  else
    (* A local abbreviation can hide the presentation selected by the user. *)
    let (head, _) := Constr.decompose_app_list ty in
    match Constr.Unsafe.kind head with
    | Constr.Unsafe.Var id =>
        match Control.hyp_value id with
        | Some _ => default_rule (Std.eval_unfold [(Std.VarRef id, Std.AllOccurrences)] ty)
        | None => None
        end
    | _ => None
    end.

(* The morphism premise depends on the point method. Present both goals in
   dependency order, with the very same eliminator used in a term proof. *)
Local Ltac2 with_methods subject rule :=
  Control.unshelve (fun () => Std.elim true subject (Some rule)).

Local Ltac2 dispatch subject use :=
  let (x, _) := subject in
  match use with
  | None =>
      match default_rule (Constr.type x) with
      | None => Std.elim false subject None
      | Some rule => with_methods subject (TacticEnv.term rule, Std.NoBindings)
      end
  | Some (p, bindings) =>
      let strict () := Std.elim false subject (Some (Constr.pretype p, bindings)) in
      Control.once (fun () => Control.plus strict (fun original =>
        (* For a bare quiver rule the scrutinee supplies the implicit
           parameters, including through a transparent type abbreviation. *)
        let flags := Constr.Pretype.Flags.set_allow_evars true Constr.Pretype.Flags.constr_flags in
        let e := Control.plus
          (fun () => Constr.Pretype.pretype flags Constr.Pretype.expected_without_type_constraint p)
          (fun _ => Control.zero original) in
        if Bool.or (belongs e @FreeEqualityGroupoid @FreeEqualityGroupoid_rect)
                   (belongs e @FreeEqualityGroupoidRel @FreeEqualityGroupoidRel_rect)
        then with_methods subject (e, bindings)
        else Control.zero original))
  end.

Ltac2 Notation "elim" c(thunk(constr)) b(thunk(with_bindings))
  u(thunk(opt(seq("using", preterm, with_bindings)))) :=
  Control.enter (fun () =>
    Control.with_holes (fun () => (c (), b (), u ()))
      (fun (x, bindings, use) => dispatch (x, bindings) use)).
