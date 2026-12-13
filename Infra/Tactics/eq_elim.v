(** Select an applicable equality elimination rule. The query form reports its effect in the current proof context. *)
From Ltac2 Require Import Ltac2 Printf.
From HoTTM.Infra.Tactics Require TacticEnv.

Module EqElim.
  Ltac2 Type rule := [ Both (ident) | FixedInitial (ident) ].

  Ltac2 rules goal :=
    (* Test small-sort schemes only in a known small sort. Trying eq_rec on
       a flexible Type universe could specialize that universe to Set. *)
    let sort := Constr.type goal in
    let small := lazy_match! (eval hnf in $sort) with
      | Prop => [Both @eq_rec; Both @eq_ind]
      | Set => [Both @eq_rec]
      | SProp => [Both @eq_sind]
      | _ => []
      end in
    List.append [Both @eq_rect; FixedInitial @eq_dom_rect] small.

  Ltac2 name r :=
    match r with Both id => id | FixedInitial id => id end.

  Ltac2 Type outcome := [ Applicable (rule, message) | Inapplicable (rule) | Unavailable (rule) ].
  Ltac2 Type exn ::= [ BadInput (message) | TrialGoal (message) | Survey (outcome list) ].

  (* Abstracting a local that occurs in t leaves a free de Bruijn index.
     The terms we inspect are closed over binders before this check. *)
  Ltac2 has_hole locals t :=
    if Constr.has_evar t then true else
    match locals with
    | [] => false
    | _ => Bool.neg (Constr.Unsafe.is_closed (Constr.Unsafe.closenl locals 1 t))
    end.

  Ltac2 unresolved p :=
    (* In context order, mark declarations whose type or body uses a hole.
       Unrelated holes may stay open while eliminating p. *)
    let locals := List.fold_left (fun acc (id, body, ty) =>
      let open_term := has_hole acc in
      if Bool.or (open_term ty) (Option.map_default open_term false body)
      then id :: acc else acc) [] (Control.hyps ()) in
    Bool.or (has_hole locals p) (has_hole locals (Control.goal ())).

  Ltac2 path id :=
    let p := Control.once_plus (fun () => Control.hyp id)
      (fun _ => Control.zero (BadInput (fprintf "No local hypothesis named %I." id))) in
    let ty := Constr.type p in
    if unresolved p then
      Control.zero (BadInput (fprintf "Resolve holes used by %I or the goal first." id))
    else
      let eq := TacticEnv.require_ref (TacticEnv.equality @eq) in
      match TacticEnv.application eq (eval hnf in $ty) with
      | Some (_, [_; x; y]) => (p, x, y)
      | _ => Control.zero (BadInput (fprintf "%I does not have HoTTM equality type." id))
      end.

  Ltac2 apply_scheme ref p :=
    let scheme := Env.instantiate ref in
    Control.unshelve (fun () => elim $p using $scheme);
    (* Strict elimination leaves just the reflexivity case, including shelves. *)
    if Int.equal (Control.numgoals ()) 1 then
      if Constr.has_evar (Control.goal ()) then Control.zero Match_failure else ()
    else Control.zero Match_failure.

  Ltac2 apply_rule r p :=
    apply_scheme (TacticEnv.require_ref (TacticEnv.equality (name r))) p.

  Ltac2 lines first_line rest :=
    Message.vbox 0 (List.fold_left (fun acc line =>
      fprintf "%m%m%m" acc (Message.break 0 0) line) first_line rest).

  Ltac2 preview r ref id p x y :=
    Control.once_plus (fun () =>
      apply_scheme ref p;
      let endpoints := match r with
        | Both _ => fprintf "Fixed endpoints: none. Abstracted: %t, %t, %I." x y id
        | FixedInitial _ => fprintf "Fixed initial endpoint: %t. Abstracted: %t, %I." x y id
        end in
      let n := name r in
      let report := lines (fprintf "  %I" n)
        [fprintf "    %m" endpoints;
         fprintf "    elim %I using @HoTTM.Foundation.Equality.%I." id n;
         fprintf "    Goal: %t" (Control.goal ())] in
      (* Even success backtracks. Only formatted text leaves the trial. *)
      Control.zero (TrialGoal report))
      (fun e => match e with
        | TrialGoal report => Applicable r report
        | _ => Inapplicable r
        end).

  Ltac2 survey id :=
    (* Roll back type inspection as well as the individual elimination trials. *)
    Control.once_plus (fun () =>
      let (p, x, y) := path id in
      let results := List.map (fun r =>
        match Env.get (TacticEnv.equality (name r)) with
        | None => Unavailable r
        | Some ref => preview r ref id p x y
        end) (rules (Control.goal ())) in
      Control.zero (Survey results))
      (fun e => match e with Survey results => results | _ => Control.zero e end).

  Ltac2 applicable results := List.map_filter (fun result =>
    match result with Applicable r msg => Some (r, msg) | _ => None end) results.
  Ltac2 candidates id := applicable (survey id).

  Ltac2 report_only suggest msg :=
    if suggest then Message.print msg else Control.zero (Tactic_failure (Some msg)).

  Ltac2 select suggest id :=
    Control.enter (fun () =>
      Control.once_plus (fun () =>
        let results := survey id in
        let choices := applicable results in
        let report msg := lines msg (List.map_filter (fun result => match result with
          | Unavailable r => Some (TacticEnv.unavailable (TacticEnv.equality (name r)))
          | _ => None end) results) in
        match choices with
        | [] =>
          let tried := List.map_filter (fun result => match result with
            | Inapplicable r => Some (Ident.to_string (name r)) | _ => None end) results in
          let msg := match tried with
            | [] => fprintf "No equality eliminator is available for %I." id
            | _ => fprintf "No applicable equality eliminator for %I. Tried %s. Check the motive and dependent hypotheses."
                     id (String.concat ", " tried)
            end in
          report_only suggest (report msg)
        | [choice] =>
          let (r, preview) := choice in
          if suggest then Message.print (report preview)
          else (apply_rule r (Control.hyp id); Message.print (report (fprintf "Using %I." (name r))))
        | _ =>
          let msg := lines (fprintf "Multiple applicable equality eliminators for %I." id)
            (List.map (fun (_, report) => report) choices) in
          report_only suggest (report msg)
        end)
        (fun e => match e with
          | BadInput msg => report_only suggest msg
          | Tactic_failure (Some msg) => report_only suggest msg
          | _ => Control.zero e
          end)).
End EqElim.

Module EqualityElimination.
  Ltac2 Notation "eq_elim" "?" p(ident) := EqElim.select true p.
  Ltac2 Notation "eq_elim" p(ident) := EqElim.select false p.
End EqualityElimination.
Export EqualityElimination.
