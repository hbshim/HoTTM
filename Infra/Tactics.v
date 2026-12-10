From Ltac2 Require Export Ltac2.
From Ltac2 Require Import Printf Unification.

Module TacticEnv.
  Ltac2 equality id := [@HoTTM; @Foundation; @Equality; id].
  Ltac2 eq_op id := [@HoTTM; @Foundation; @Equality; @Eq; id].
  Ltac2 equivalence id := [@HoTTM; @Foundation; @Equivalence; id].

  Ltac2 unavailable path :=
    fprintf "Unavailable declaration: %s." (String.concat "." (List.map Ident.to_string path)).

  Ltac2 missing path := Control.zero (Tactic_failure (Some (unavailable path))).

  Ltac2 require_ref path :=
    match Env.get path with
    | Some r => r
    | None => missing path
    end.

  Ltac2 term path := Env.instantiate (require_ref path).

  (* Constr.equal compares canonical global names (including module aliases).
     Give the comparison head the same universe instance: only its name is
     being compared. Never typecheck or return this synthetic head. *)
  Ltac2 application ref t :=
    let (head, args) := Constr.decompose_app_list t in
    let same kind := Constr.equal head (Constr.Unsafe.make kind) in
    let matches := match (ref, Constr.Unsafe.kind head) with
      | (Std.IndRef i, Constr.Unsafe.Ind _ u) => same (Constr.Unsafe.Ind i u)
      | (Std.ConstRef c, Constr.Unsafe.Constant _ u) => same (Constr.Unsafe.Constant c u)
      | (Std.ConstructRef c, Constr.Unsafe.Constructor _ u) => same (Constr.Unsafe.Constructor c u)
      | _ => false
      end in
    if matches then Some (head, args) else None.

  Ltac2 equality_goal () :=
    let eq := require_ref (equality @eq) in
    match application eq (Control.goal ()) with
    | Some (head, [ty; x; y]) => (head, ty, x, y)
    | _ => Control.zero Match_failure
    end.
End TacticEnv.

(* Path words are Ltac2 lists of the original typed terms. A missing proof
   below means conversion, so an unchanged subexpression needs no transport. *)
Module Concat.
  Ltac2 fail msg := Control.zero (Tactic_failure (Some msg)).
  Ltac2 op id := TacticEnv.term (TacticEnv.eq_op id).
  Ltac2 base id := TacticEnv.term (TacticEnv.equality id).
  (* A local abbreviation can stand for an entire word or for its inverse.
     Preserve ordinary named mathematical functions as individual factors. *)
  Ltac2 rec application ref t :=
    match TacticEnv.application ref t with
    | Some hit => Some hit
    | None =>
      let (head, _) := Constr.decompose_app_list t in
      match Constr.Unsafe.kind head with
      | Constr.Unsafe.Var id =>
        match Control.hyp_value id with
        | Some _ => application ref (Std.eval_unfold [(Std.VarRef id, Std.AllOccurrences)] t)
        | None => None
        end
      | _ => None
      end
    end.
  Ltac2 view path t := application (TacticEnv.require_ref path) t.
  Ltac2 same p q := if Constr.equal p q then true else Unification.conv_current p q.

  Ltac2 equation t :=
    match view (TacticEnv.equality @eq) (Std.eval_hnf t) with
    | Some (head, [a; x; y]) => (head, a, x, y)
    | _ => fail (fprintf "Expected a HoTTM equality, found %t." t)
    end.
  Ltac2 endpoints ty :=
    let (_, _, x, y) := equation ty in (x, y).
  Ltac2 operands t :=
    match view (TacticEnv.eq_op @concat) t with
    | Some (_, [_; _; _; _; p; q]) => Some (p, q)
    | _ => None
    end.
  Ltac2 rec factors t tail :=
    match operands t with
    | None => t :: tail
    | Some (p, q) => factors p (factors q tail)
    end.
  Ltac2 cat p q := let c := op @concat in constr:($c _ _ _ _ $p $q).
  Ltac2 inv p := let i := op @inv in constr:($i _ _ _ $p).
  Ltac2 identity x := let r := base @refl in constr:($r _ $x).
  Ltac2 law1 id p := let f := op id in constr:($f _ _ _ $p).
  Ltac2 assoc p q r := let a := op @assoc in constr:($a _ _ _ _ _ $p $q $r).
  Ltac2 prepend p h :=
    let f := base @ap in let c := op @concat in
    constr:($f _ _ (fun t => $c _ _ _ _ $p t) _ _ $h).
  Ltac2 append h q :=
    let f := base @ap in let c := op @concat in
    constr:($f _ _ (fun t => $c _ _ _ _ t $q) _ _ $h).
  Ltac2 chain h k :=
    match h, k with
    | Some p, Some q => Some (cat p q)
    | None, _ => k
    | _, None => h
    end.
  Ltac2 block xs :=
    match xs with [] => None | x :: rest => Some (List.fold_left cat x rest) end.
  Ltac2 around pre middle post extend_left extend_right :=
    let value := match pre with None => middle | Some p => extend_left p middle end in
    match post with None => value | Some q => extend_right value q end.
  Ltac2 group l m r := around l m r cat cat.
  Ltac2 lift l h r := around l h r prepend append.

  (* Rotate l · (p · q) to (l · p) · q, then normalize each exposed right
     operand. The accumulated left operand is already left-associated. *)
  Ltac2 rec normalize_after l r :=
    match operands r with
    | None => (cat l r, None)
    | Some (p, q) =>
      let (lp, hp) := normalize_after l p in
      let (out, hq) := normalize_after lp q in
      (out, chain (Some (assoc l p q)) (chain (Option.map (fun h => append h q) hp) hq))
    end.
  Ltac2 rec normalize t :=
    match operands t with
    | None => (t, None)
    | Some (p, q) =>
      let (l, hp) := normalize p in
      let (out, hq) := normalize_after l q in
      (out, chain (Option.map (fun h => append h q) hp) hq)
    end.
  Ltac2 reassociate source target :=
    if same source target then None else
      let (_, h) := normalize source in let (_, k) := normalize target in
      chain h (Option.map inv k).
  Ltac2 through l h r :=
    let step := match l with None => h | Some p => cat p h end in
    match r with None => step | Some q => cat step q end.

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
  Ltac2 join sep msgs :=
    match msgs with
    | [] => Message.of_string ""
    | first :: rest => List.fold_left (fun a b => fprintf "%m%m%m" a sep b) first rest
    end.
  Ltac2 describe xs := join (Message.of_string ", ") (List.map Message.of_constr xs).
  Ltac2 lines msgs := Message.vbox 0 (join (Message.break 0 0) msgs).

  Ltac2 Type plan := { target : constr; prove : constr -> constr; report : message }.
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

  Ltac2 Type exn ::= [ Preview (message) ].
  Ltac2 run plan query place :=
    Control.enter (fun () =>
      let inspect () := plan (Option.is_some place) (match place with
        | None => Control.goal () | Some id => Constr.type (Control.hyp id) end) in
      if query then
        (* Even successful conversion and type inspection can allocate universes. *)
        let msg := Control.once_plus (fun () =>
          let p := inspect () in Control.zero (Preview (p.(report))))
          (fun e => match e with Preview m => m | Tactic_failure (Some m) => m
                    | _ => Control.zero e end) in Message.print msg
      else let p := inspect () in
        match place with
        | None =>
          let id := Fresh.in_goal @residual in
          let f := Constr.in_context id (p.(target)) (fun () =>
            let h := p.(prove) (Control.hyp id) in exact $h) in
          refine '($f _)
        | Some id =>
          let new := Fresh.in_goal @cancelled in
          let h := p.(prove) (Control.hyp id) in
          Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier new)))
                        (p.(target)) (Some (fun () => exact $h)));
          Std.move new (Std.MoveAfter id);
          Control.once_plus (fun () => Std.clear [id]) (fun _ =>
            fail (fprintf "Cannot replace %I because its proof occurs in the goal or another hypothesis." id));
          Std.rename [(new, id)]
        end).
End Concat.

Module EqualityTactics.
  Ltac2 refl0 argument :=
    Control.enter (fun () =>
      let (ty, point) := match argument with
        | None =>
          let (_, ty, x, y) := TacticEnv.equality_goal () in
          if Constr.equal x y then (ty, x) else Control.zero Match_failure
        | Some a => (Constr.type a, a)
        end in
      let ctor := TacticEnv.term (TacticEnv.equality @refl) in
      exact ($ctor $ty $point)).
  Ltac2 Notation "refl" a(opt(open_constr)) := refl0 a.

  Ltac2 cancel_concat0 query loc := Concat.run Concat.cancel_plan query loc.
  Ltac2 simplify_concat0 query := Concat.run Concat.simplify_plan query None.
  Ltac2 Notation "cancel_concat" loc(opt(seq("in", ident))) := cancel_concat0 false loc.
  Ltac2 Notation "cancel_concat" "?" loc(opt(seq("in", ident))) := cancel_concat0 true loc.
  Ltac2 Notation "simplify_concat" := simplify_concat0 false.
  Ltac2 Notation "simplify_concat" "?" := simplify_concat0 true.
End EqualityTactics.
Export EqualityTactics.

Module EndpointTactics.
  Ltac2 lhs0 m :=
    let (eq, _, a, b) := TacticEnv.equality_goal () in
    Control.once_plus (fun () => change ($eq _ $m $b)) (fun _ =>
      let concat := TacticEnv.term (TacticEnv.eq_op @concat) in
      refine '($concat _ _ _ _ (_ : $eq _ $a $m) (_ : $eq _ $m $b))).
  Ltac2 Notation "lhs" m(constr) := lhs0 m.

  Ltac2 rhs0 m :=
    let (eq, _, a, b) := TacticEnv.equality_goal () in
    Control.once_plus (fun () => change ($eq _ $a $m)) (fun _ =>
      let concat := TacticEnv.term (TacticEnv.eq_op @concat) in
      refine '($concat _ _ _ _ (_ : $eq _ $a $m) (_ : $eq _ $m $b)); Control.cycle 1).
  Ltac2 Notation "rhs" m(constr) := rhs0 m.

  Ltac2 inverse0 () :=
    let (eq, _, a, b) := TacticEnv.equality_goal () in
    let inv := TacticEnv.term (TacticEnv.eq_op @inv) in
    refine '($inv _ _ _ (_ : $eq _ $b $a)).
  Ltac2 Notation "inverse" := inverse0 ().
End EndpointTactics.
Export EndpointTactics.

Module Construction.
  Ltac2 construct0 () := unshelve econstructor.
  Ltac2 Notation "construct" := construct0 ().
End Construction.
Export Construction.

Module EquivalenceTactics.
  Ltac2 pathelim0 e :=
    let principle := TacticEnv.term (TacticEnv.equivalence @equiv_path_ind) in
    elim $e using $principle.
  Ltac2 Notation "pathelim" e(constr) := pathelim0 e.

  Ltac2 sig_eq_elim0 () :=
    let (_, _, w, v) := TacticEnv.equality_goal () in
    let name := TacticEnv.equivalence @sig_eq in
    let path := match Env.get name with
      | Some r => let sig_eq := Env.instantiate r in constr:($sig_eq _ _ $w $v)
      | None =>
        (* Before section discharge A and B are in the section context. *)
        let open_name := [@HoTTM; @Foundation; @Equivalence; @SigmaIdentity; @sig_eq] in
        match Env.get open_name with
        | Some r => let sig_eq := Env.instantiate r in constr:($sig_eq $w $v)
        | None => TacticEnv.missing name
        end
      end in
    let transport := TacticEnv.term (TacticEnv.equality @transport) in
    let inv := TacticEnv.term (TacticEnv.eq_op @inv) in
    refine '($transport _ (fun T : Type => T) _ _ ($inv _ _ _ $path) _).
  Ltac2 Notation "sig_eq_elim" := sig_eq_elim0 ().
End EquivalenceTactics.
Export EquivalenceTactics.

Module LogicTactics.
  Ltac2 contradiction0 p :=
    let initial := TacticEnv.term [@HoTTM; @Foundation; @Logic; @initial_to] in
    match p with
    | None => apply $initial
    | Some p => exact ($initial _ $p)
    end.
  Ltac2 Notation "contradiction" p(opt(constr)) := contradiction0 p.
End LogicTactics.
Export LogicTactics.

Module UnivalenceTactic.
  Ltac2 ua0 () :=
    let univalence := TacticEnv.term (TacticEnv.equivalence @ua) in apply $univalence.
  Ltac2 Notation "ua" := ua0 ().
  Tactic Notation "ua" := ltac2:(ua0 ()).
End UnivalenceTactic.
Export UnivalenceTactic.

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
