(** Inspect and reassociate words of equalities and apply or preview a proof of the resulting equation. *)
From Ltac2 Require Import Ltac2 Printf Unification.
From HoTTM.Infra.Tactics Require TacticEnv.

(* Path words are Ltac2 lists of the original typed terms. A missing proof
   below means conversion, so an unchanged subexpression needs no transport. *)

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

Ltac2 join sep msgs :=
  match msgs with
  | [] => Message.of_string ""
  | first :: rest => List.fold_left (fun a b => fprintf "%m%m%m" a sep b) first rest
  end.
Ltac2 describe xs := join (Message.of_string ", ") (List.map Message.of_constr xs).
Ltac2 lines msgs := Message.vbox 0 (join (Message.break 0 0) msgs).

Ltac2 Type plan := { target : constr; prove : constr -> constr; report : message }.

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
