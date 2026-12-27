(** Register HoTTM's funext and univalence witnesses and expose Trocq transfer along equalities. *)
From Ltac2 Require Import Printf.
(* Use the native equality notation throughout the public foundation. *)
From Trocq Require Export -(notations) Trocq.
From Trocq Require Export Common TypeWitness RelPaths Relnm TrocqLtac2.
From HoTTM.Foundation Require Export Equivalence.
Declare ML Module "HoTTM.ua".

Trocq Register Funext Equivalence.eq_of_pt_eq happly_funext.
Trocq Register RelationPaths relation_path path_relation_section.

Definition id_to_param {A B : Type} (p : A = B) : Param44.Rel A B :=
  eq_relation p.

Export HoTTM.Infra.Tactics.ua.

(** The univalence command registers the computational map on cones. *)
Univalence Definition pullback_cones {T X Y Z : Type} (f : X → Z) (u : Y → Z) :
  (T → Pullback.object f u) = @Pullback.cone T X Y Z f u.
Proof. ua. exact (pullback_universal f u). Defined.

(** A structural action of equivalences computes substitution along univalence
    if it computes the identity action. Both directions include the specified
    equality witness. These criteria apply, in particular, to Trocq's maps
    on function types. *)
Definition substitution_realization (P : Type → Type)
  (action : ∏ A B (e : A ≃ B), P A → P B)
  (identity : ∏ A x, x = action A A (id_equiv A) x)
  {A B} (e : A ≃ B) (x : P A) :
  eq_dom_rect A (λ X _ ↦ P X) x B (ua e) = action A B e x.
Proof.
  refine '(Eq.concat _ (ap (λ k ↦ action A B k x) (ua_counit e))).
  generalize (ua e). intro p. revert x. destruct p. apply identity.
Defined.

Definition inverse_substitution_realization (P : Type → Type)
  (action : ∏ A B (e : A ≃ B), P B → P A)
  (identity : ∏ A x, x = action A A (id_equiv A) x)
  {A B} (e : A ≃ B) (x : P B) :
  eq_cod_rect B (λ X _ ↦ P X) x A (ua e) = action A B e x.
Proof.
  refine '(Eq.concat _ (ap (λ k ↦ action A B k x) (ua_counit e))).
  generalize (ua e). intro p. revert x. destruct p. apply identity.
Defined.

(* Recover the motive from Rocq's selected occurrences. Trocq's arrow rule
   already implements covariance, contravariance and conjugation. Only use
   its graph when the whole motive has the certified shape. *)
Local Ltac2 rec substitution_graph p :=
  lazy_match! p with
  | @Eq.inv _ _ _ ?q =>
    let (e, direct) := substitution_graph q in (e, Bool.neg direct)
  | _ =>
    let code := eval hnf in $p in
    lazy_match! code with @Equivalence.ua _ _ ?e => (e, true) end
  end.

Local Ltac2 substitution_map f e forward :=
  let typ := Constr.type e in
  lazy_match! typ with
  | @Equiv ?a _ =>
    let universe := match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda binder _ => Constr.Binder.type binder
      | _ => Control.zero Match_failure
      end in
    let variable := constr:(fun X : $universe => X) in
    Control.once_plus (fun () => Std.unify f variable;
      if forward then constr:(Equiv.map $e) else constr:(Equiv.inverse $e))
    (fun _ =>
      let at_a := eval cbv beta in ($f $a) in
      lazy_match! at_a with
      | ?dom -> ?cod =>
        let graph := constr:(mkParam11 (Equiv.map $e) (Equiv.inverse $e)) in
        (* At A both a fixed A and the variable X look like A. Keep the
           choice open until the whole abstracted arrow agrees with f. *)
        let pick ty := Control.plus (fun () => Std.unify ty a; (variable,graph))
          (fun _ => (constr:(fun _ : $universe => $ty), constr:(mkParam11 (id $ty) (id $ty)))) in
        let (d, rd) := pick dom in let (c, rc) := pick cod in
        Std.unify f constr:(fun X : $universe => $d X -> $c X);
        let r := constr:(Param11_arrow _ _ $rd _ _ $rc) in
        if forward then constr:(Param11.map _ _ $r) else constr:(Param11.comap _ _ $r)
      end)
  end.

Ltac2 Set SyntheticRewrite.computation := fun p f forward =>
  (* An equality between numbers or other elements can have an expensive
     transparent proof. Only inspect the proof of an equality between types. *)
  lazy_match! Constr.type p with
  | @Equality.eq ?carrier _ _ =>
    match Constr.Unsafe.kind (eval hnf in $carrier) with
    | Constr.Unsafe.Sort _ => ()
    | _ => Control.zero Match_failure
    end
  end;
  let (e, direct) := substitution_graph p in
  substitution_map f e (Bool.equal direct forward).

(* Resolve the registered constant at this occurrence's universe instance.
   Check conversion again after section discharge or module substitution. *)
Elpi Tactic hottm_path_graph.
Elpi Accumulate Plugin "hottm-companions".
Elpi Accumulate lp:{{
  % Generated companions copy the complete context of the path, including
  % proof-only levels. The foundational funext has its own inferred context:
  % its body supplies the actual equivalence and its elaborated instance.
  pred companion i:gref, o:gref, o:bool.
  companion Path Equiv tt :- trocq.db.equiv-companion Path Equiv, !.
  companion Path Equiv ff :- coq.locate "HoTTM.Foundation.Equivalence.funext" Path,
                             coq.locate "HoTTM.Foundation.Equivalence.funext_equiv" Equiv.

  pred graph i:term, o:term, o:bool.
  graph P R ff :-
    coq.safe-dest-app P Head Args, (Head = global Path ; Head = pglobal Path _),
    companion Path Companion SharedContext,
    coq.reduction.lazy.whd P (app [U, A, B, Actual]),
    (U = global UA ; U = pglobal UA _), coq.locate "HoTTM.Foundation.Equivalence.ua" UA,
    if (SharedContext = tt)
       (if (Head = pglobal _ I) (EHead = pglobal Companion I) (EHead = global Companion),
        coq.mk-app EHead Args E)
       (E = Actual, coq.safe-dest-app E EHead _,
        (EHead = global Companion ; EHead = pglobal Companion _)),
    coq.typecheck E _ ok, coq.unify-eq Actual E ok,
    coq.mk-app {coq.env.global {coq.locate "Trocq.Common.equiv_to_param"} } [A,B,E] R,
    coq.typecheck R _ ok, !.
  graph (app [Inv, _, _, _, P]) R Reversed :-
    (Inv = global Ref ; Inv = pglobal Ref _), coq.locate "HoTTM.Foundation.Equality.Eq.inv" Ref,
    graph P R Inner, if (Inner = tt) (Reversed = ff) (Reversed = tt).

  % A whole endpoint takes priority over one contained in a compound type.
  pred match-rank i:list term, i:term, i:term, o:int.
  match-rank _ T X 2 :- coq.unify-eq T X ok, !.
  match-rank Vars T X 1 :- (pi mark\ sigma out\
    (pi s\ copy s mark :- sigma original\ prune original Vars, original = s, coq.unify-eq s X ok, !)
      => (copy T out, occurs mark out)), !.
  match-rank _ _ _ 0.

  solve (goal C _ _ _ [trm P, trm Default, trm Subject] as Goal) Goals :-
    if (graph P Direct Reversed) (
      coq.typecheck Direct (app [_, A, B]) ok,
      std.map C (d\ v\ (d = decl v _ _ ; d = def v _ _ _)) Vars,
      match-rank Vars Subject A Left, match-rank Vars Subject B Right,
      if (Left = Right, Left > 0)
        (coq.ltac.fail 0 "Both path endpoints match. Specify the orientation with 'using' and the equivalence")
        (if (Right > Left ; Right = 0, Left = 0, Reversed = tt)
           (coq.mk-app {coq.env.global {coq.locate "Trocq.Hierarchy.Param44_sym"} } [A,B,Direct] R)
           (R = Direct))
    ) (R = Default),
    refine.typecheck R Goal Goals.
}}.

(* Elpi consults the companion registry at the universe instance of the path. *)
Local Ltac2 select_graph (p : constr) (fallback : constr) (subject : constr) :=
  ltac1:(p r s |- elpi hottm_path_graph ltac_term:(p) ltac_term:(r) ltac_term:(s))
    (Ltac1.of_constr p) (Ltac1.of_constr fallback) (Ltac1.of_constr subject).

Local Ltac2 path_graph p subject :=
  let fallback := constr:(id_to_param $p) in
  constr:((ltac2:(select_graph p fallback subject)) : Param44.Rel _ _).

Ltac2 Type exn ::= [ EndpointsUnify ].
(* Roll back instantiations made while checking either orientation. *)
Local Ltac2 matches_endpoint x y :=
  Control.once_plus (fun () => Std.unify x y; Control.zero EndpointsUnify)
    (fun ex => match ex with EndpointsUnify => true | _ => false end).

Local Ltac2 goal_under relation :=
  let goal := Control.goal () in
  lazy_match! Constr.type relation with
  | Param44.Rel ?src ?dst =>
    if matches_endpoint src goal then
      let sort := Constr.type src in TrocqLtac2.under relation constr:(fun T : $sort => T)
    else if matches_endpoint dst goal then
      Control.zero (Tactic_failure (Some (fprintf "trocq_path expected the left endpoint %t." src)))
    else
      let abstracted := eval pattern $src in $goal in
      lazy_match! abstracted with
      | ?body _ => TrocqLtac2.under relation body
      | _ => Control.zero (Tactic_failure (Some (fprintf "The goal contains no occurrence of %t." src)))
      end
  end.

Local Ltac2 goal_path arg :=
  let p := Control.once_plus (fun () => Constr.pretype arg) (fun _ =>
    let p := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      Constr.Pretype.expected_without_type_constraint arg in
    let goal := Control.goal () in
    lazy_match! Constr.type p with
    | @Equality.eq _ ?src ?dst =>
      if matches_endpoint src goal then
        if matches_endpoint dst goal then
          Control.zero (Tactic_failure (Some (Message.of_string "Both endpoints match. Supply the path arguments.")))
        else Std.unify src goal
      else Std.unify dst goal
    end;
    if Constr.has_evar p then
      Control.zero (Tactic_failure (Some (Message.of_string "The goal does not determine all equality arguments.")))
    else p) in
  goal_under (path_graph p (Control.goal ())).

Local Ltac2 forward_under relation h name :=
  let witness := Fresh.in_goal @transfer_relation in
  Std.pose (Some witness) relation;
  let r := Control.hyp witness in
  let value := constr:(ltac2:(TrocqLtac2.forward r h)) in
  Std.pose (Some name) value;
  Std.subst [witness].

Ltac2 Notation "trocq_path" p(preterm) := Control.enter (fun () => goal_path p).
Ltac2 Notation "trocq_path" p(preterm) "in" h(ident) "as" name(ident) :=
  Control.enter (fun () =>
    let h := Control.hyp h in forward_under (path_graph (Constr.pretype p) (Constr.type h)) h name).
Ltac2 Notation "trocq_relation" r(thunk(constr)) "in" h(ident) "as" name(ident) :=
  Control.enter (fun () => forward_under (r ()) (Control.hyp h) name).

(* The constructive graph used by ordinary transfers also represents ua e. *)
Lemma equiv_to_param_graph {A B : Type} (e : A ≃ B) :
  eq_relation (ua e) = equiv_to_param e.
Proof.
  apply param44_ext. refine '(funext_equiv _ _ _). intro a. refine '(funext_equiv _ _ _). intro b.
  exact (path_relation_graph (ua e) a b ·
         ap (fun f : A ≃ B => (Equality.eq (f a) b : Type)) (ua_counit e))%_eq.
Defined.

Lemma path_relation_inverse {A B : Type} (p : A = B) :
  eq_relation (p⁻¹%_eq) = Param44_sym A B (eq_relation p).
Proof.
  revert B p. apply (eq_dom_rect A).
  apply param44_ext. refine '(funext_equiv _ _ _). intro x. refine '(funext_equiv _ _ _). intro y.
  exact (eq_inversion x y).
Defined.

Definition equiv_to_param_inverse_graph {A B : Type} (e : A ≃ B) :
  eq_relation ((ua e)⁻¹%_eq) = Param44_sym A B (equiv_to_param e) :=
  (path_relation_inverse (ua e) · ap (Param44_sym A B) (equiv_to_param_graph e))%_eq.

Definition equiv_to_param_path {A B : Type} (e : A ≃ B) :
  relation_path (equiv_to_param e) = ua e :=
  ((ap relation_path (equiv_to_param_graph e))⁻¹ · relation_path_section (ua e))%_eq.

(* Read the path and its computational graph from the existing bridge theorem.
   The compatibility proof is checked here. Only the chosen relation goes to
   the translator, including when compatibility itself is opaque. *)
Local Ltac2 explicit_graph p e k :=
  if Constr.has_evar k then
    Control.zero (Tactic_failure (Some (Message.of_string "Supply a compatibility proof without holes.")))
  else
    lazy_match! Constr.type constr:(equiv_to_param_graph $e) with
    | @Equality.eq _ (@eq_relation _ _ ?code) ?graph =>
      let cert := Constr.type k in
      Control.once_plus (fun () => Std.unify cert constr:($p = $code); graph)
        (fun _ => Control.once_plus
          (fun () => Std.unify cert constr:($p = ($code)⁻¹%_eq); constr:(Param44_sym _ _ $graph))
          (fun _ => Control.zero (Tactic_failure (Some (Message.of_string
            "Supply an equality with ua of the equivalence or its inverse.")))))
    end.

Ltac2 Notation "trocq_path" p(preterm) "using" e(thunk(constr)) k(thunk(opt(seq("by", constr))))
    location(opt(seq("in", ident, "as", ident))) :=
  Control.enter (fun () =>
    let p := Constr.pretype p in
    let k := match k () with Some k => k | None => constr:(refl $p) end in
    let r := explicit_graph p (e ()) k in
    match location with
    | None => goal_under r
    | Some loc => let (h, name) := loc in forward_under r (Control.hyp h) name
    end).
