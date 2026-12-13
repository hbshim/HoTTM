(** Cancel common boundary factors in an equality of composites, in the goal or a hypothesis. The query form previews the residual equality. *)
From Ltac2 Require Import Ltac2 Printf.
From HoTTM.Infra.Tactics Require Import Concat.

Module CancelPlan.
  (* The longest prefix is consumed first. Applying the same test to the
     reversed remainders finds a disjoint suffix and cannot skip a factor. *)
  Ltac2 rec common seen xs ys :=
    match xs, ys with
    | x :: xt, y :: yt =>
      if same x y then common (x :: seen) xt yt else (seen, xs, ys)
    | _, _ => (seen, xs, ys)
    end.
  Ltac2 residual origin pre rest post point :=
    match block rest with
    | Some m => (m, reassociate origin (group pre m post))
    | None =>
      let m := identity point in
      let (source, pad) := match pre, post with
        | Some p, _ => (group None p post, lift None (law1 @counit p) post)
        | None, Some q => (q, inv (law1 @unit q))
        | None, None => Control.throw Assertion_failure
        end in
      (m, chain (reassociate origin source) (Some pad))
    end.

  Ltac2 cancel_plan in_hyp ty :=
    let (eq, carrier, lhs, rhs) := equation ty in
    let (initial, _) := endpoints carrier in
    if Bool.and (Option.is_none (operands lhs)) (Option.is_none (operands rhs))
    then fail (Message.of_string "No concatenation at either boundary.") else
    let (rev_pre, xs, ys) := common [] (factors lhs []) (factors rhs []) in
    let (suffix, rx, ry) := common [] (List.rev xs) (List.rev ys) in
    if Bool.and (List.is_empty rev_pre) (List.is_empty suffix)
    then fail (Message.of_string "No common boundary factors.") else
    let prefix := List.rev rev_pre in let pre := block prefix in let post := block suffix in
    let point := match rev_pre with
      | [] => initial | p :: _ => let (_, y) := endpoints (Constr.type p) in y end in
    let (l, hl) := residual lhs pre (List.rev rx) post point in
    let (r, hr) := residual rhs pre (List.rev ry) post point in
    let goal := constr:($eq _ $l $r) in
    let prove h :=
      if in_hyp then
        let full := through (Option.map inv hl) h hr in
        let prefix_eq := match post with None => full | Some q =>
          let f := op @rcancel in constr:($f _ _ _ _ _ _ $q $full) end in
        match pre with None => prefix_eq | Some p =>
          let f := op @lcancel in constr:($f _ _ _ _ $p _ _ $prefix_eq) end
      else through hl (lift pre h post) (Option.map inv hr) in
    { target := goal; prove := prove;
      report := lines [fprintf "Common prefix: [%m]" (describe prefix);
                       fprintf "Common suffix: [%m]" (describe suffix);
                       fprintf "Residual equality: %t" goal] }.

End CancelPlan.

Module CancelConcat.
  Ltac2 cancel_concat0 query loc := Concat.run CancelPlan.cancel_plan query loc.
  Ltac2 Notation "cancel_concat" loc(opt(seq("in", ident))) := cancel_concat0 false loc.
  Ltac2 Notation "cancel_concat" "?" loc(opt(seq("in", ident))) := cancel_concat0 true loc.
End CancelConcat.
Export CancelConcat.
