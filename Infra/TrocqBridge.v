(** Register HoTTM's funext and univalence witnesses and expose Trocq transfer along equalities. *)
Require Import Corelib.Init.Ltac.
(* Use the native equality notation throughout the public foundation. *)
From Trocq Require Export -(notations) Trocq.
From Trocq Require Export Common TypeWitness RelPaths Relnm TrocqLtac2.
From HoTTM.Foundation Require Export Equivalence.
Export Datatypes.
Declare ML Module "HoTTM.ua".

Trocq Register Funext Equivalence.path_from_homotopy happly_funext.
Trocq Register RelationPaths relation_path path_relation_section.

Definition id_to_param {A B : Type} (p : A = B) : Param44.Rel A B :=
  path_relation p.

Export HoTTM.Infra.Tactics.ua.

(* Resolve the registered constant at this occurrence's universe instance.
   Check conversion again after section discharge or module substitution. *)
Elpi Tactic hottm_path_graph.
Elpi Accumulate Plugin "hottm-companions".
Elpi Accumulate lp:{{
  % The foundation declares the funext pair before the transfer backend loads.
  pred companion i:gref, o:gref.
  companion P E :- trocq.db.equiv-companion P E, !.
  companion P E :- coq.locate "HoTTM.Foundation.Equivalence.funext" P,
                   coq.locate "HoTTM.Foundation.Equivalence.funext_equiv" E.

  pred graph i:term, o:term, o:bool.
  graph P R ff :-
    coq.safe-dest-app P Head Args, (Head = global (const Path) ; Head = pglobal (const Path) _),
    companion (const Path) (const Companion),
    if (Head = pglobal _ I) (EHead = pglobal (const Companion) I)
                            (EHead = global (const Companion)),
    coq.mk-app EHead Args E,
    coq.reduction.lazy.whd P (app [U, A, B, Actual]),
    (U = global UA ; U = pglobal UA _), coq.locate "HoTTM.Foundation.Equivalence.ua" UA,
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

Local Ltac transfer_under r body :=
  elpi trocq "using" ltac_term:(r) ltac_term:(body).

Local Ltac trocq_goal_under r :=
  lazymatch type of r with
  | Param44.Rel ?src ?dst =>
    lazymatch goal with |- ?g =>
      (* Prefer a convertible whole goal before abstracting any subterms. *)
      tryif unify g src then
        let s := type of src in
        let body := constr:(fun T : s => T) in
        transfer_under r body
      else tryif unify g dst then
        fail 0 "trocq_path expected the left endpoint" src
               "but the goal is the right endpoint" dst
      else
        let body :=
          match goal with
          | _ => let patterned := eval pattern src in g in
                 lazymatch patterned with ?body _ => body end
          | _ => fail 0 "trocq_path could not abstract" src "in goal" g
                        "for transfer to" dst
          end in
        transfer_under r body
    end
  end.

Local Ltac path_graph p subject :=
  let default := constr:(id_to_param p) in
  constr:(ltac:(elpi hottm_path_graph ltac_term:(p) ltac_term:(default)
                  ltac_term:(subject)) : Param44.Rel _ _).

Local Ltac trocq_path_with arg :=
  let p := open_constr:(arg) in
  lazymatch goal with |- ?g =>
    (* An already elaborated input can contain a goal evar. Only newly omitted
       arguments need inference from a whole endpoint before subterm search. *)
    tryif has_evar p then
      tryif (let known := constr:(arg) in idtac) then idtac
      else lazymatch type of p with
      | @Equality.eq _ ?src ?dst =>
        (tryif assert_succeeds (unify src g) then
          tryif assert_succeeds (unify dst g) then
            fail 0 "Both endpoints match the goal. Supply the arguments explicitly."
          else unify src g
        else unify dst g);
        tryif has_evar p then fail 0 "The goal does not determine all equality arguments."
        else idtac
      end
    else idtac;
    let r := path_graph p g in trocq_goal_under r
  end.

Tactic Notation "trocq_path" uconstr(p) := trocq_path_with p.
Ltac2 Notation "trocq_path" p(preterm) :=
  ltac1:(p |- trocq_path_with p) (Ltac1.of_preterm p).

Local Ltac trocq_forward r h name :=
  (* The structural rules are polymorphic skeletons. Hold the user's witness
     at its supplied instance while Elpi elaborates those rules. *)
  let witness := fresh name "_relation" in
  pose (witness := r);
  elpi trocq "forward" ltac_term:(witness) ltac_term:(h)
    ltac_tactic:(fun value => pose (name := value));
  subst witness.

Tactic Notation "trocq_path" uconstr(p) "in" hyp(h) "as" ident(name) :=
  let p := constr:(p) in
  let t := type of h in
  let r := path_graph p t in trocq_forward r h name.
Ltac2 Notation "trocq_path" p(preterm) "in" h(ident) "as" name(ident) :=
  let p := Constr.pretype p in
  ltac1:(p h name |- trocq_path p in h as name)
    (Ltac1.of_constr p) (Ltac1.of_constr (Control.hyp h)) (Ltac1.of_ident name).

Tactic Notation "trocq_relation" constr(r) "in" hyp(h) "as" ident(name) :=
  trocq_forward r h name.
Ltac2 Notation "trocq_relation" r(constr) "in" h(ident) "as" name(ident) :=
  ltac1:(r h name |- trocq_forward r h name)
    (Ltac1.of_constr r) (Ltac1.of_constr (Control.hyp h)) (Ltac1.of_ident name).

(* The constructive graph used by ordinary transfers also represents ua e. *)
Lemma equiv_to_param_graph {A B : Type} (e : A ≃ B) :
  path_relation (ua e) = equiv_to_param e.
Proof.
  apply param44_ext. refine '(funext_equiv _ _ _). intro a. refine '(funext_equiv _ _ _). intro b.
  exact (path_relation_graph (ua e) a b ·
         ap (fun f : A ≃ B => (Equality.eq (f a) b : Type)) (ua_counit e))%_eq.
Defined.

Lemma path_relation_inverse {A B : Type} (p : A = B) :
  path_relation (p⁻¹%_eq) = Param44_sym A B (path_relation p).
Proof.
  revert B p. apply (eq_dom_rect A).
  apply param44_ext. refine '(funext_equiv _ _ _). intro x. refine '(funext_equiv _ _ _). intro y.
  apply Equivalence.ua. equiv_from_qinv.
  exact {| QuasiInvertibleMap.map := @Eq.inv A x y; QuasiInvertibleMap.inv := @Eq.inv A y x;
           QuasiInvertibleMap.unit := fun q => (Eq.invol q)⁻¹%_eq; QuasiInvertibleMap.counit := fun q => Eq.invol q |}.
Defined.

Definition equiv_to_param_inverse_graph {A B : Type} (e : A ≃ B) :
  path_relation ((ua e)⁻¹%_eq) = Param44_sym A B (equiv_to_param e) :=
  (path_relation_inverse (ua e) · ap (Param44_sym A B) (equiv_to_param_graph e))%_eq.

Definition equiv_to_param_path {A B : Type} (e : A ≃ B) :
  relation_path (equiv_to_param e) = ua e :=
  ((ap relation_path (equiv_to_param_graph e))⁻¹ · relation_path_section (ua e))%_eq.

(* Read the path and its computational graph from the existing bridge theorem.
   The compatibility proof is checked here. Only the chosen relation goes to
   the translator, including when compatibility itself is opaque. *)
Local Ltac with_explicit_graph p e compatibility use :=
  tryif has_evar compatibility then fail 0 "trocq_path needs a compatibility proof without holes"
  else
    let certificate := constr:(equiv_to_param_graph e) in
    lazymatch type of certificate with
    | @Equality.eq _ (@path_relation _ _ ?code) ?graph =>
      let kt := type of compatibility in
      let checks q := let expected := constr:(p = q) in unify kt expected in
      tryif checks code then use graph
      else tryif checks (code⁻¹%_eq) then
        let reversed := constr:(Param44_sym _ _ graph) in use reversed
      else fail 0 "trocq_path expected a path equal to ua of the equivalence or its inverse."
                  "Use 'by' with a proof of that equality."
    end.

Local Ltac trocq_path_using p e k h name :=
  with_explicit_graph p e k ltac:(fun r => trocq_forward r h name).
Local Ltac trocq_goal_using p e k :=
  with_explicit_graph p e k ltac:(fun r => trocq_goal_under r).

Tactic Notation "trocq_path" uconstr(p) "using" constr(e) "by" constr(k) :=
  let p := constr:(p) in trocq_goal_using p e k.
Tactic Notation "trocq_path" uconstr(p) "using" constr(e) :=
  let p := constr:(p) in let k := constr:(refl p) in trocq_goal_using p e k.
Tactic Notation "trocq_path" uconstr(p) "using" constr(e) "by" constr(k)
    "in" hyp(h) "as" ident(name) :=
  let p := constr:(p) in trocq_path_using p e k h name.
Tactic Notation "trocq_path" uconstr(p) "using" constr(e) "in" hyp(h) "as" ident(name) :=
  let p := constr:(p) in
  let k := constr:(refl p) in trocq_path_using p e k h name.
Ltac2 Notation "trocq_path" p(preterm) "using" e(constr) k(opt(seq("by", constr)))
    location(opt(seq("in", ident, "as", ident))) :=
  let p := Constr.pretype p in
  let k := match k with Some k => k | None => constr:(refl $p) end in
  let p := Ltac1.of_constr p in let e := Ltac1.of_constr e in let k := Ltac1.of_constr k in
  match location with
  | None => ltac1:(p e k |- trocq_goal_using p e k) p e k
  | Some loc =>
    let (h, name) := loc in
    ltac1:(p e k h name |- trocq_path_using p e k h name)
      p e k (Ltac1.of_constr (Control.hyp h)) (Ltac1.of_ident name)
  end.
