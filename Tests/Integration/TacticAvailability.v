From HoTTM.Infra.Tactics Require Import All.

Local Ltac2 here tail := List.append [@HoTTM; @Tests; @Integration; @TacticAvailability] tail.
Local Ltac2 present path :=
  let r := TacticEnv.require_ref path in
  Control.assert_true (List.equal Ident.equal path (Env.path r)).
Local Ltac2 absent path := Control.assert_true (Option.is_none (Env.get path)).

(* Only the identifier data in this definition survive an absent declaration. *)
Local Ltac2 use_ap_a t :=
  let rule := TacticEnv.term (here [@apA]) in exact ($rule _ $t).
Fail Ltac2 static_term () := constr:(apA).
Fail Ltac2 static_pattern t := lazy_match! t with | apA => () end.
Fail Ltac2 static_reference () := reference:(apA).
Fail Ltac2 spliced_pattern (head : constr) t :=
  lazy_match! t with | $head _ => () end.

Module Unrelated.
  Definition apA := Prop.
End Unrelated.
Goal forall (A : Type) (p : A), A.
  intros A p.
  absent [@p].
  absent (here [@apA]). Fail use_ap_a (Control.hyp @p).
  eq_elim? p. Fail eq_elim p.
  Fail pathelim p. Fail contradiction. Fail ua.
  exact p.
Qed.

Polymorphic Definition apA@{u} (A : Type@{u}) (x : A) := x.
Local Ltac2 static_term () := constr:(apA).
Local Ltac2 static_pattern t := lazy_match! t with | apA => () end.
Local Ltac2 static_reference () := reference:(apA).

Polymorphic Example available@{u |} (A : Type@{u}) (x : A) : A.
Proof.
  absent (here [@available]).
  present (here [@apA]).
  let paths := List.map Env.path (Env.expand [@apA]) in
  List.iter (fun path => Control.assert_true (List.exist (List.equal Ident.equal path) paths))
    [here [@Unrelated; @apA]; here [@apA]].
  let other := TacticEnv.require_ref (here [@Unrelated; @apA]) in
  Control.assert_true (Option.is_none (TacticEnv.application other constr:(apA A x))).
  use_ap_a (Control.hyp @x).
Defined.

(* The first application is at the carrier's level and the second at the
   strictly higher level. Sharing a universe instance would constrain them. *)
Polymorphic Definition fresh_instances@{lo hi | lo < hi}
  (A : Type@{lo}) (x : A) : A.
Proof.
  let path := here [@apA] in
  let f := TacticEnv.term path in let g := TacticEnv.term path in
  Control.assert_false (Constr.equal f g);
  Std.unify f constr:(@apA@{lo}); Std.unify g constr:(@apA@{hi});
  exact ($f ($g Type@{lo} A) x).
Defined.

Module Outer.
  Module Inner.
    Section Contexts.
      Variable carrier : Type.
      Let temporary := carrier.
      Local Definition local_type := carrier.
      Definition public_type := carrier.
      Ltac2 Eval present [@carrier].
      Ltac2 Eval present [@temporary].
      Ltac2 Eval present (here [@Outer; @Inner; @Contexts; @local_type]).
      Ltac2 Eval absent (here [@Outer; @Inner; @local_type]).
      Goal Type.
        let t := TacticEnv.term (here [@Outer; @Inner; @Contexts; @public_type]) in exact $t.
      Defined.
    End Contexts.
    Ltac2 Eval absent [@temporary].
    Ltac2 Eval absent (here [@Outer; @Inner; @Contexts; @local_type]).
    Ltac2 Eval present (here [@Outer; @Inner; @local_type]).
    Goal Type.
      let t := TacticEnv.term (here [@Outer; @Inner; @public_type]) in exact ($t Set).
    Defined.
  End Inner.
End Outer.
Ltac2 Eval present (here [@Outer; @Inner; @local_type]).

Module Type Interface.
  Parameter exposed : Type.
End Interface.
Module Sealed : Interface.
  Definition exposed := Prop.
  Local Definition hidden := Set.
  Ltac2 Eval present (here [@Sealed; @hidden]).
End Sealed.
Ltac2 Eval absent (here [@Sealed; @hidden]).

Module Protected.
  #[private(matching)] Inductive box : Type := pack (A : Type).
End Protected.
Ltac2 Eval present (here [@Protected; @box]).
Ltac2 Eval present (here [@Protected; @pack]).
Fail Definition reveal (b : Protected.box) := match b with Protected.pack a => a end.

Inductive mark (A : Type) := marked (x : A).
Goal forall (A : Type) (x : A), mark A.
  intros A x.
  let ind := TacticEnv.require_ref (here [@mark]) in
  match TacticEnv.application ind (Control.goal ()) with
  | Some (_, [a]) => Control.assert_true (Constr.equal a (Control.hyp @A))
  | _ => Control.zero Match_failure
  end.
  let ref := TacticEnv.require_ref (here [@marked]) in
  let ctor := Env.instantiate ref in let witness := constr:($ctor A x) in
  Control.assert_true (Constr.is_constructor ctor);
  Control.assert_true (Option.is_some (TacticEnv.application ref witness)); exact $witness.
Defined.
