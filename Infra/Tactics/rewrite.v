(** Rewrite synthetic equality by based elimination. Rocq abstracts the selected
    occurrences and elaborates lemma arguments in the current proof context. *)
From Ltac2 Require Import Ltac2 Printf.
From HoTTM.Infra.Tactics Require TacticEnv.
Declare ML Module "HoTTM.rewrite".

Module SyntheticRewrite.
  Ltac2 miss () := Control.zero Match_failure.

  Ltac2 endpoints p :=
    let eq := TacticEnv.require_ref (TacticEnv.equality @eq) in
    let ty := Constr.type p in
    match TacticEnv.application eq (eval hnf in $ty) with
    | Some (_, [_; x; y]) => (x, y)
    | _ => miss ()
    end.

  (* A later stage may supply a map with a known computation rule. The
     elimination branch is sufficient up to and including Equivalence. *)
  Ltac2 mutable computation (_p : constr) (_f : constr) (_forward : bool) : constr := miss ().

  Ltac2 @ external abstract_selected : constr -> bool -> int list -> constr -> constr option :=
    "HoTTM.rewrite" "abstract_selected".

  Ltac2 abstract_occurrences src occs ty :=
    let result := match occs with
      | Std.AllOccurrences => abstract_selected src false [] ty
      | Std.AllOccurrencesBut ns => abstract_selected src false ns ty
      | Std.OnlyOccurrences ns => abstract_selected src true ns ty
      | Std.NoOccurrences => None
      end in
    match result with Some f => f | None => miss () end.

  Ltac2 family src occs ty :=
    Control.once_plus (fun () =>
      match occs with Std.AllOccurrences => () | _ => miss () end;
      Std.unify src ty;
      let sort := Constr.type src in constr:(fun X : $sort => X))
      (fun _ => abstract_occurrences src occs ty).

  Ltac2 map_in_family p f forward :=
    Control.once_plus (fun () => computation p f forward) (fun _ =>
      let (x, y) := endpoints p in
      let fixed := if forward then x else y in
      let other := if forward then y else x in
      let rule := TacticEnv.term (TacticEnv.equality
        (if forward then @eq_dom_rect else @eq_cod_rect)) in
      constr:(fun v : $f $fixed =>
        $rule _ $fixed (fun z _ => $f z) v $other $p)).

  Ltac2 proof_for data forward subject :=
    let (lemma, bindings) := data in
    Control.once_plus (fun () =>
      match bindings with Std.NoBindings => () | _ => miss () end;
      let (x,y) := endpoints lemma in
      let src := if forward then x else y in
      if Constr.has_evar src then
        multi_match! subject with
        | context [?node] => if Constr.Unsafe.is_closed node then (Std.unify src node; lemma) else miss ()
        end
      else lemma)
    (fun _ =>
      let eq := TacticEnv.term (TacticEnv.equality @eq) in
      (* Matching and instantiation are Rocq operations. Premises left by
         apply become ordinary side goals of the rewrite. *)
      multi_match! subject with
      | context [?node] =>
        if Constr.Unsafe.is_closed node then
          let ty := Constr.type node in
          if forward then
            open_constr:((ltac2:(Std.apply false true [fun () => data] None; Control.shelve ())) :
              $eq $ty $node _)
          else
            open_constr:((ltac2:(Std.apply false true [fun () => data] None; Control.shelve ())) :
              $eq $ty _ $node)
        else miss ()
      end).

  (* Only the proof can tell us that a loop reduces to reflexivity. A loop
     can act even when its motive has the same value at both ends. Do not
     iterate it indefinitely, including when reindexing changes later types. *)
  Ltac2 select data forward again occs ty :=
    let p := proof_for data forward ty in
    let (x,y) := endpoints p in
    if again then
      if Unification.conv_current x y then miss () else ()
    else if Constr.equal x y then
      let r := TacticEnv.require_ref (TacticEnv.equality @refl) in
      if Option.is_some (TacticEnv.application r (eval hnf in $p)) then
        Control.zero (Tactic_failure (Some (fprintf "%t reduces to reflexivity." p)))
      else ()
    else ();
    (p, family (if forward then x else y) occs ty).

  Ltac2 rewrite_concl select forward occs :=
    let ty := Control.goal () in
    let at_type ty :=
      let (p, f) := select occs ty in
      let back := map_in_family p f (Bool.neg forward) in
      refine '($back _); (cbv beta) in
    Control.once_plus (fun () => at_type ty) (fun err =>
      (* An eliminator may leave its motive applied to a constructor.
         Preserve occurrence numbering on the original surface term. *)
      match occs with
      | Std.AllOccurrences =>
        let reduced := eval cbv beta in $ty in
        if Constr.equal ty reduced then Control.zero err else at_type reduced
      | _ => Control.zero err
      end).

  (* A universally quantified lemma can match an occurrence containing the
     bound variable. Open the binder in Rocq's own context and close it
     again after rewriting. Numbered selections keep their original scope. *)
  Ltac2 rec concl select forward occs :=
    Control.once_plus (fun () => rewrite_concl select forward occs) (fun err =>
      match occs with
      | Std.AllOccurrences =>
        match Constr.Unsafe.kind (Control.goal ()) with
        | Constr.Unsafe.Prod binder _ =>
          let name := Fresh.in_goal (Option.default @x (Constr.Binder.name binder)) in
          Std.intro (Some name) None;
          concl select forward occs;
          Std.revert [name]
        | _ => Control.zero err
        end
      | _ => Control.zero err
      end).

  Ltac2 uses ids term :=
    Bool.neg (Constr.Unsafe.is_closed (Constr.Unsafe.closenl ids 1 term)).

  Ltac2 hyp select forward id occs :=
    let original := Control.hyp id in
    let ty := Constr.type original in
    let (p, f) := select occs ty in
    let names := List.fold_left (fun ids (name,body,ty) =>
      if Bool.or (uses ids ty) (Option.map_default (uses ids) false body)
      then name :: ids else ids) [id] (Control.hyps ()) in
    if Bool.or (Int.gt (List.length names) 1) (uses [id] (Control.goal ())) then
      (* Reindex just the selected occurrences in the domain. Later uses
         of the hypothesis are pulled back along that same substitution. *)
      let ids := List.rev names in
      Std.revert ids;
      let section := Control.goal () in
      let body := match Constr.Unsafe.kind section with
        | Constr.Unsafe.Prod binder rest => Constr.Unsafe.make (Constr.Unsafe.Lambda binder rest)
        | _ => miss ()
        end in
      let reindex := TacticEnv.term (TacticEnv.equality @reindex_section) in
      let path := if forward then p else
        let inv := TacticEnv.term (TacticEnv.eq_op @inv) in constr:($inv _ _ _ $p) in
      refine '($reindex _ $f _ _ $path $body _);
      List.iter (fun name => Std.intro (Some name) None) ids
    else
      let action := map_in_family p f forward in
      let tmp := Fresh.in_goal @rewritten in
      Std.assert (Std.AssertValue tmp constr:($action $original));
      Std.move tmp (Std.MoveAfter id);
      Std.clear [id]; Std.rename [(tmp,id)].

  Ltac2 once_at data forward cl again :=
    let select := select data forward again in
    let run_concl () :=
      match cl.(Std.on_concl) with Std.NoOccurrences => miss () | occs => concl select forward occs end in
    match cl.(Std.on_hyps) with
    | Some [] => run_concl ()
    | Some locs =>
      List.iter (fun (id,occs,part) =>
        match part with
        | Std.InHypValueOnly => Control.zero (Tactic_failure (Some (Message.of_string
            "Synthetic substitution acts on the type of a hypothesis.")))
        | _ => hyp select forward id occs
        end) locs;
      match cl.(Std.on_concl) with Std.NoOccurrences => () | _ => run_concl () end
    | None =>
      let (lemma,_) := data in
      let changed := { contents := false } in
      let attempt k := Control.once_plus (fun () => k (); changed.(contents) := true) (fun _ => ()) in
      List.iter (fun (id,_,_) =>
        if uses [id] lemma then () else attempt (fun () => hyp select forward id Std.AllOccurrences))
        (Control.hyps ());
      attempt run_concl;
      if changed.(contents) then () else miss ()
    end.

  Ltac2 one rw cl side :=
    let forward := match rw.(Std.rew_orient) with Some Std.RTL => false | _ => true end in
    let step again :=
      Control.unshelve (fun () => once_at (rw.(Std.rew_equatn) ()) forward cl again);
      if Int.gt (Control.numgoals ()) 1 then Control.cycle (-1) else ();
      match side with None => () | Some solve => Control.extend [fun () => ()] solve [] end in
    let rec times n := if Int.gt n 0 then (step false; Control.focus 1 1 (fun () => times (Int.sub n 1))) else () in
    let rec up_to n := if Int.gt n 0 then
      Control.once_plus (fun () => step false; Control.focus 1 1 (fun () => up_to (Int.sub n 1))) (fun _ => ())
      else () in
    let rec many () := Control.once_plus (fun () => step true; Control.focus 1 1 many) (fun _ => ()) in
    let first () := step false; Control.focus 1 1 many in
    match rw.(Std.rew_repeat) with
    | Std.Precisely n => times n | Std.UpTo n => up_to n
    | Std.RepeatStar => Control.once_plus first (fun _ => ()) | Std.RepeatPlus => first ()
    end.

  Ltac2 rec ends_in_equality eq ty :=
    match TacticEnv.application eq ty with
    | Some _ => true
    | None =>
      match Constr.Unsafe.kind ty with
      | Constr.Unsafe.Prod _ body => ends_in_equality eq body
      | _ => false
      end
    end.

  Ltac2 rec run rws cl side :=
    match rws with
    | [] => ()
    | rw :: rest =>
      (* Leave Rocq's rewriting of other relations available to ordinary clients. *)
      Control.once_plus (fun () => one rw cl side) (fun err =>
        let (lemma,_) := rw.(Std.rew_equatn) () in
        let ty := Constr.type lemma in
        match Env.get (TacticEnv.equality @eq) with
        | Some eq =>
          if ends_in_equality eq (eval hnf in $ty) then
            match err with Match_failure => Control.zero (Tactic_failure (Some (fprintf
              "No well-typed occurrence for %t. Select occurrences with 'at' or expose the family with 'change'." lemma))) | _ => Control.zero err end
          else Std.rewrite false [rw] cl side
        | None => Std.rewrite false [rw] cl side
        end);
      Control.focus 1 1 (fun () => run rest cl side)
    end.
End SyntheticRewrite.

Ltac2 Notation "rewrite" rw(list1(rewriting, ",")) cl(opt(clause))
  side(opt(seq("by", thunk(tactic)))) :=
  Control.enter (fun () => SyntheticRewrite.run rw (default_on_concl cl) side).
