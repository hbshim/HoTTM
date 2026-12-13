(** Simplify a word of equalities by units, inverse cancellation and reassociation. The query form previews each reduction. *)
From Ltac2 Require Import Ltac2 Printf.
From HoTTM.Infra.Tactics Require Import Concat.
From HoTTM.Infra.Tactics Require TacticEnv.

Module SimplifyPlan.
  (* A redex records its actual subword and a proof for that subword.
     An inverse may cancel a whole parenthesized block in either direction. *)
  Ltac2 Type redex := { prefix : constr list; old : constr; reduced : constr;
                        law : constr; suffix : constr list; reason : message }.
  Ltac2 rec consume xs ys :=
    match xs, ys with
    | [], _ => Some ys
    | x :: xt, y :: yt => if same x y then consume xt yt else None
    | _, [] => None
    end.
  Ltac2 is_identity t :=
    if Option.is_some (view (TacticEnv.equality @refl) t) then true else
      let (x, _) := endpoints (Constr.type t) in same t (identity x).
  Ltac2 rec next seen rest :=
    match rest with
    | [] => None
    | x :: tail =>
      let skip () := next (x :: seen) tail in
      if is_identity x then
        match tail, seen with
        | y :: ys, _ => Some { prefix := List.rev seen; old := cat x y; reduced := y;
             law := law1 @unit y; suffix := ys; reason := (fprintf "Remove left identity before %t." y) }
        | [], y :: ys => Some { prefix := List.rev ys; old := cat y x; reduced := y;
             law := inv (law1 @counit y); suffix := []; reason := (fprintf "Remove right identity after %t." y) }
        | [], [] => None
        end
      else match view (TacticEnv.eq_op @inv) x with
        | Some (_, [_; a; b; p]) =>
          let word := factors p [] in
          match consume word tail with
          | Some ys => Some { prefix := List.rev seen; old := cat x p; reduced := identity b;
                law := law1 @linv p; suffix := ys; reason := (fprintf "Cancel inverse followed by %t." p) }
          | None =>
            match consume (List.rev word) seen with
            | Some ys => Some { prefix := List.rev ys; old := cat p x; reduced := identity a;
                  law := law1 @rinv p; suffix := tail; reason := (fprintf "Cancel %t followed by its inverse." p) }
            | None => skip ()
            end
          end
        | _ => skip ()
        end
    end.
  Ltac2 rec simplify_word t word :=
    match next [] word with
    | None => let (out, proof) := normalize t in
              (out, proof, if Option.is_some proof then [Message.of_string "Associate to the left."] else [])
    | Some step =>
      let l := block (step.(prefix)) in let r := block (step.(suffix)) in
      let h := reassociate t (group l (step.(old)) r) in
      let changed := group l (step.(reduced)) r in
      let rest := List.append (step.(prefix)) (step.(reduced) :: step.(suffix)) in
      let (out, tail, notes) := simplify_word changed rest in
      (out, chain h (chain (Some (lift l (step.(law)) r)) tail), step.(reason) :: notes)
    end.
  (* Simplify inside equality inverses by congruence. Other function heads
     are atomic. In particular this never distributes an inverse over a word. *)
  Ltac2 rec under_inverses visit t :=
    match operands t with
    | Some (p, q) =>
      let (l, hl, lnotes) := under_inverses visit p in
      let (r, hr, rnotes) := under_inverses visit q in
      match hl, hr with
      | None, None => (t, None, [])
      | _, _ => (cat l r, chain (Option.map (fun h => append h q) hl)
                                (Option.map (prepend l) hr), List.append lnotes rnotes)
      end
    | None =>
      match view (TacticEnv.eq_op @inv) t with
      | Some (i, [a; x; y; p]) =>
        let (r, proof, notes) := visit p in
        match proof with
        | None => (t, None, [])
        | Some h =>
          let f := base @ap in
          (constr:($i $a $x $y $r), Some constr:($f _ _ ($i $a $x $y) _ _ $h),
           List.map (fun m => fprintf "Under inverse: %m" m) notes)
        end
      | _ => (t, None, [])
      end
    end.
  Ltac2 rec simplify t :=
    let (s, h, inner) := under_inverses simplify t in
    let (out, k, outer) := simplify_word s (factors s []) in
    (out, chain h k, List.append inner outer).
  Ltac2 simplify_plan _ ty :=
    let (eq, carrier, lhs, rhs) := equation ty in let _ := endpoints carrier in
    let (l, hl, left_notes) := simplify lhs in
    let (r, hr, right_notes) := simplify rhs in
    if Bool.and (Option.is_none hl) (Option.is_none hr)
    then fail (Message.of_string "Both expressions are already simplified and left-associated.") else
    let goal := constr:($eq _ $l $r) in
    { target := goal; prove := (fun h => through hl h (Option.map inv hr));
      report := lines (List.concat [List.map (fun m => fprintf "Left: %m" m) left_notes;
                    List.map (fun m => fprintf "Right: %m" m) right_notes;
                    [fprintf "Residual equality: %t" goal]]) }.

End SimplifyPlan.

Module SimplifyConcat.
  Ltac2 simplify_concat0 query := Concat.run SimplifyPlan.simplify_plan query None.
  Ltac2 Notation "simplify_concat" := simplify_concat0 false.
  Ltac2 Notation "simplify_concat" "?" := simplify_concat0 true.
End SimplifyConcat.
Export SimplifyConcat.
