From HoTTM.Infra Require Export (notations) RocqNumberBridge.
(* Keep digit constructors such as RocqNumberBridge.x0 qualified in mathematical proofs. *)
Export BasicTypes.
Include HoTTM.Infra.Tactics.refl.
Include HoTTM.Infra.Tactics.cancel_concat.CancelConcat.
Include HoTTM.Infra.Tactics.simplify_concat.SimplifyConcat.
Export HoTTM.Infra.Tactics.eq_elim.EqualityElimination.

Declare Scope eq_scope.
Delimit Scope eq_scope with eq.
Open Scope eq_scope.

Section Identity.
  (* Let the generated Set eliminator specialize eq_rect at Set. *)
  Local Set Universe Minimization ToSet.

  Inductive eq@{u} {A : Type@{u}} : A → A → Type :=
  | refl : ∏ (x:A), (@eq A x x).
End Identity.

Register eq   as trocq.paths.
Register refl as trocq.idpath.
Bind Scope eq_scope with eq.

Notation "a '=' b :> A" := (@eq A a b).
Notation "a '=' b" := (eq a b).

Notation eq_unbased_rect := eq_rect (only parsing).

Module Eq.

  Definition concat@{u} {A:Type@{u}} {x y z:A} :
    (eq@{u} x y) → ((eq@{u} y z) → (eq@{u} x z)).
  Proof.
    intro p. revert z. elim p using eq_rect@{u u}. clear x y p; intros x.
    intros z q. elim q using eq_rect@{u u}. clear x z q. intros x.
    exact (refl@{u} x).
  Defined.
  (* The two eliminations compute a path once both operands reach refl. *)
  Arguments concat {A x y z} !_%_eq !_%_eq.
  Register concat as trocq.concat.

  Local Notation "p '·' q" := (concat p q) : eq_scope.

  Definition assoc@{u} {A:Type@{u}}{x y z w:A}
    (p: eq@{u} x y) (q: eq@{u} y z) (r: eq@{u} z w):
    eq@{u} (concat@{u} p (concat@{u} q r)) (concat@{u} (concat@{u} p q) r).
  Proof.
    revert z w q r. elim p using eq_rect@{u u}. clear x y p. intros x.
    intros z w q. revert w. elim q using eq_rect@{u u}. clear x z q; intros x.
    intros w r. elim r using eq_rect@{u u}. clear x w r; intros x.
    simpl. exact (refl@{u} (refl@{u} x)).
  Defined.

  (* Equivalence.eq_inversion identifies the two identity types via this map. *)

  Definition inv@{u} {A:Type@{u}} {x y : A}:
    (eq@{u} x y) → (eq@{u} y x).
  Proof.
    intros p. elim p using eq_rect@{u u}. clear x y p; intros x.
    exact (refl@{u} x).
  Defined.

  Arguments inv {A x y} p%_eq.
  Register Eq.inv as trocq.inverse.

  Local Notation "p '⁻¹'" := (inv p) : eq_scope.

  Definition linv@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} (inv@{u} p) p) (refl@{u} y).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition rinv@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} p (inv@{u} p)) (refl@{u} x).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition counit@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} p (concat@{u} p (refl@{u} y)).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition unit@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} (refl@{u} x) p) p.
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition invol@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (inv@{u} (inv@{u} p)) p.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Theorem lcancel@{u} {A:Type@{u}} {x y z:A} (p: eq@{u} x y) {q r: eq@{u} y z}:
    (eq@{u} (concat@{u} p q) (concat@{u} p r)) → (eq@{u} q r).
  Proof.
    revert z q r. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    intros z q r β. (* β : refl x · q = refl x · r *)
    exact (concat@{u} (concat@{u} (inv@{u} (unit@{u} q)) β) (unit@{u} r)).
  Defined.

  Theorem rcancel@{u} {A:Type@{u}} {x y z:A} {p q: eq@{u} x y} (r: eq@{u} y z):
    (eq@{u} (concat@{u} p r) (concat@{u} q r)) → (eq@{u} p q).
  Proof.
    revert x p q. elim r using eq_rect@{u u}. clear y z r; intros y; simpl.
    intros x p q α. (* α : p · refl y = q · refl y *)
    exact (concat@{u} (concat@{u} (counit@{u} p) α) (inv@{u} (counit@{u} q))).
  Defined.

  Theorem div@{u} {A:Type@{u}} {x y z:A}
    {p: eq@{u} x y} {q: eq@{u} y z} {r: eq@{u} x z}:
    (eq@{u} (concat@{u} p q) r) → (eq@{u} q (concat@{u} (inv@{u} p) r)).
  Proof.
    revert z q r. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    intros z q r β. (* β: refl x · q = r *)
    exact (concat@{u}
             (concat@{u} (inv@{u} (unit@{u} q)) β)
             (inv@{u} (unit@{u} r))).
  Defined.

  Theorem codiv@{u} {A:Type@{u}} {x y z:A}
    {p: eq@{u} x z} {q: eq@{u} x y} {r: eq@{u} y z}:
    (eq@{u} p (concat@{u} q r)) → (eq@{u} (concat@{u} p (inv@{u} r)) q).
  Proof.
    revert x p q. elim r using eq_rect@{u u}. clear y z r; intros y; simpl.
    intros x p q α. (* α : p = q · refl y *)
    exact (concat@{u}
             (concat@{u} (inv@{u} (counit@{u} p)) α)
             (inv@{u} (counit@{u} q))).
  Defined.

End Eq.

Module EqNotations.
  Notation "p '·' q" := (Eq.concat p q) : eq_scope.
  Notation "p '⁻¹'" := (Eq.inv p) : eq_scope.

  Include HoTTM.Infra.Tactics.lhs.
  Include HoTTM.Infra.Tactics.rhs.
  Include HoTTM.Infra.Tactics.inverse.
End EqNotations.
Export EqNotations.

(********************)
(* Non-dependent ap *)
(********************)

Definition ap@{u} {A:Type@{u}} {B:Type@{u}}(f: A → B) {x y: A}:
  (eq@{u} x y) → (eq@{u} (f x) (f y)).
Proof.
  intros p. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (f x)).
Defined.
Register ap as trocq.ap.

Theorem ap_id@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
  (eq@{u} (ap@{u} (id A)  p) p).
Proof. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
       exact (refl@{u} (refl@{u} x)).
Defined.

Definition ap_compose@{u} {A B C:Type@{u}}
  (f: A → B) (g: B → C) {x y:A} (p: eq@{u} x y):
  (eq@{u}
     (ap@{u} (g ∘ f) p)
     (((ap@{u} g) ∘ (ap@{u} f)) p)).
Proof.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (refl@{u} (g (f x)))).
Defined.

Theorem ap_concat@{u|} {A:Type@{u}} {B:Type@{u}}
  (f: A→B) {x y z:A} (p: eq@{u} x y) (q: eq@{u} y z):
  (eq@{u}
     (ap@{u} f (Eq.concat@{u} p q))
     (Eq.concat@{u} (ap@{u} f p) (ap@{u} f q))).
Proof.
  revert z q. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros z q.
  pose (α := (ap@{u} (ap@{u} f) (Eq.unit@{u} q))).
  pose (α0 := (Eq.inv@{u} (Eq.unit@{u} (ap@{u} f q)))).
  exact (Eq.concat@{u} α α0).
Defined.

Definition ap_inv@{u} {A B:Type@{u}}
  (f: A → B) {x y:A} (p: eq@{u} x y):
  (eq@{u} (ap@{u} f (Eq.inv@{u} p)) (Eq.inv@{u} (ap@{u} f (p)))).
Proof.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (refl@{u} (f x))).
Defined.

(******************)
(* More on Eq.inv *)
(******************)

Definition invconcat_to_concatinv@{u} {A:Type@{u}} {x y z:A}
  (p: eq@{u} x y) (q: eq@{u} y z):
  (eq@{u}
     (Eq.inv@{u} (Eq.concat@{u} p q))
     (Eq.concat@{u} (Eq.inv@{u} q) (Eq.inv@{u} p))).
Proof.
  revert z q. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros z q.
  pose (α := (ap@{u} Eq.inv@{u} (Eq.unit@{u} q))).
  pose (α0 := (Eq.counit@{u} (Eq.inv@{u} q))).
  exact (Eq.concat@{u} α α0).
Defined.

Theorem inveq_to_eqinv@{u} {A:Type@{u}} {x y:A}
  {p: eq@{u} x y} {q: eq@{u} y x}:
  (eq@{u} (Eq.inv@{u} p) q) → (eq@{u} p (Eq.inv@{u} q)).
Proof.
  intros α.
  pose (αinv := ap@{u} Eq.inv@{u} α).
  pose (α0 := (Eq.inv@{u} (Eq.invol@{u} p))).
  exact (Eq.concat@{u} α0 αinv).
Defined.

Theorem inveqinv_to_eq@{u} {A:Type@{u}} {x y:A} {p q: eq@{u} x y}:
  (eq@{u} (Eq.inv@{u} p) (Eq.inv@{u} q)) → (eq@{u} p q).
Proof.
  intro αinv.
  pose (α := (Eq.inv@{u} (Eq.invol@{u} p))).
  pose (α0 := (ap@{u} Eq.inv@{u} αinv)).
  pose (α1 := (Eq.invol@{u} q)).
  exact (Eq.concat@{u} (Eq.concat@{u} α α0) α1).
Defined.

(*************)
(* Transport *)
(*************)

Definition transport@{u} {A:Type@{u}} (B: A → Type@{u}) {x y:A} :
  (eq@{u} x y) → (B x → B y).
Proof.
  intros p.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (id (B x)).
Defined.

Definition transportconst@{u} {A B:Type@{u}} {x y:A}
  (p:eq@{u} x y) (b:B): (eq@{u} (transport@{u} (λ (_:A) ↦ B) p b) b).
Proof.
  revert b.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros b. exact (refl@{u} b).
Defined.

Definition transport_compose@{u}
  {A B:Type@{u}} (C: B → Type@{u})
  (f: A → B) {x y: A} (p: eq@{u} x y) (u: C (f x)) :
  eq@{u} (transport@{u} (λ t ↦ C (f t)) p u) (transport@{u} C (ap@{u} f p) u).
Proof. revert u.
       elim p using eq_rect@{u u}; clear x y p; intros x; simpl.
       intros u. exact (refl@{u} u).
Defined.

Module Sig.
  Export BasicTypes.Sig.

  (* Generalized Sigma uniqueness (HoTT Book, Lemma 2.3.2).
     At reflexivity it reconstructs w from its projections. Path induction
     extends this eta rule to any base equality starting at w.1. *)
  Definition base_change@{u} {A:Type@{u}} {B: A → Type@{u}}
    (w : Sig@{u} A B) {b : A} (p : eq@{u} (Sig.pr1@{u} w) b):
    eq@{u} w (pair@{u} b (transport@{u} B p (Sig.pr2@{u} w))).
  Proof.
    revert b p.
    elim w using Sig_rect@{u u}; intros a b; clear w; simpl.
    intros a0 pa0.
    revert b. elim pa0 using eq_rect@{u u}; clear a a0 pa0; intros a; simpl.
    intros b. exact (refl@{u} (Sig.pair@{u} a b)).
  Defined.

  Theorem ap_pr1_base_change@{u} {A:Type@{u}} {B: A → Type@{u}}
    (w : Sig@{u} A B) {a0 : A} (p : eq@{u} (Sig.pr1@{u} w) a0):
    (eq@{u} (ap@{u} (@pr1@{u} A B) (base_change@{u} w p)) p).
  Proof.
    revert a0 p. elim w using Sig_rect@{u u}; intros a b a0 p.
    simpl in p. revert b.
    elim p using eq_rect@{u u}; clear a a0 p; intros a; simpl.
    intros b. exact (refl@{u} (refl@{u} a)).
  Defined.

  Section Lift.

    (* Lifts of a specified base equality with prescribed fiber endpoints. *)
    Definition lift@{u} {A : Type@{u}} (B : A → Type@{u})
      {a0 a1 : A} (base_eq : eq@{u} a0 a1) (b0: B a0) (b1: B a1): Type@{u}.
    Proof. exact (eq@{u} (transport@{u} B base_eq b0) b1). Defined.

    Arguments lift _ / _ _ _ : simpl nomatch.

    Definition lift_rect@{u} (A : Type@{u}) (B : A → Type@{u})
      (C : ∏ (a0 a1:A) (p: eq@{u} a0 a1) (b0:B a0) (b1: B a1),
          (lift@{u} B p b0 b1) → Type@{u})
      (ind_base_unbased: ∏ (a:A) (b:B a), C a a (refl@{u} a) b b (refl@{u} b)) :
      ∏ (a0 a1:A) (pa: eq@{u} a0 a1) (b0: B a0) (b1: B a1)
        (pb : lift@{u} B pa b0 b1), C a0 a1 pa b0 b1 pb.
    (* ind rule for B:((transport B pa b0) = b1) → Type  *)
    Proof.
      intros a0 a1 pa.
      elim pa using eq_rect@{u u}. clear a0 a1 pa; intros a0; simpl.
      intros b0 b1 pb.
      elim pb using eq_rect@{u u}. clear b0 b1 pb; intros b0; simpl.
      exact (ind_base_unbased a0 b0).
    Defined.

    Definition lift_concat@{u} {A:Type@{u}} {B : A → Type@{u}}
      {a a0 a1:A} {base_eq: eq@{u} a a0} {base_eq0: eq@{u} a0 a1}
      {b: B a} {b0: B a0} {b1: B a1} :
      (lift@{u} B base_eq b b0)
        → (lift@{u} B base_eq0 b0 b1)
          → (lift@{u} B (Eq.concat@{u} base_eq base_eq0) b b1).
    (* lift for (pb0 ↦ pb1 ↦ pb0·pb1): (b0=b1) → (b1=b2) → (b0=b2) *)
    Proof.
      revert a1 base_eq0 b b0 b1.
      elim base_eq using eq_rect@{u u}. clear a a0 base_eq; intros a a1 base_eq0 b b0 b1; simpl.
      revert b b0 b1.
      elim base_eq0 using eq_rect@{u u}. clear a a1 base_eq0; intros a b b0 b1; simpl.
      intros p. revert b1. elim p using eq_rect@{u u}. clear b b0 p; intros b b1; simpl.
      intros p. elim p using eq_rect@{u u}. clear b b1 p; intros b; simpl.
      exact (refl@{u} b).
    Defined.

    Definition lift_concat_left@{u} {A:Type@{u}} {B : A → Type@{u}} {a a0:A}
      {p: eq@{u} a a0} {b b': B a} {b0: B a0}:
      (eq@{u} b b') → (lift@{u} B p b' b0) → (lift@{u} B p b b0).
    Proof.
      revert b b' b0.
      elim p using eq_rect@{u u}. clear a a0 p; intros a b b' b0; simpl.
      intros p q. exact (Eq.concat@{u} p q).
    Defined.

    Definition lift_inv@{u} {A:Type@{u}} {B: A → Type@{u}}
      {a a0:A} {p: eq@{u} a a0} {b: B a} {b0 : B a0} :
      (lift@{u} B p b b0) → (lift@{u} B (Eq.inv@{u} p) b0 b).
    Proof.
      revert b b0; elim p using eq_rect@{u u}; clear a a0 p; intros a b b0; simpl.
      intros p. exact (Eq.inv@{u} p).
    Defined.

    Definition lift_const@{u} {A B :Type@{u}}
      {a a0: A} {p: eq@{u} a a0} {b b0: B} :
      (eq@{u} b b0) → (lift@{u} (fun _ => B) p b b0).
    Proof.
      revert b b0; elim p using eq_rect@{u u}; clear a a0 p; intros a b b0; simpl.
      exact (id (eq@{u} b b0)).
    Defined.

    Definition lift_const_inv@{u} {A B: Type@{u}}
      {a a0: A} {p: eq@{u} a a0} {b b0: B}:
      (lift@{u} (fun _ => B) p b b0) → (eq@{u} b b0).
    Proof.
      revert b b0; elim p using eq_rect@{u u}; clear a a0 p; intros a b b0; simpl.
      exact (id (eq@{u} b b0)).
    Defined.

    (* Lifting into a constant family preserves concatenation. *)
    Definition lift_const_preserves_concat@{u} {A B: Type@{u}}
      {a a0 a1: A} {p: eq@{u} a a0} {p0: eq@{u} a0 a1}
      {b b0 b1: B} (q: eq@{u} b b0) (q0: eq@{u} b0 b1):
      (eq@{u}
         (lift_concat@{u} (lift_const@{u} (p:=p) q) (lift_const@{u} (p:=p0) q0))
         (lift_const@{u} (p:=(Eq.concat@{u} p p0)) (Eq.concat@{u} q q0))).
    Proof.
      revert a1 p0; elim p using eq_rect@{u u}; clear a a0 p; intros a a1 p0.
      elim p0 using eq_rect@{u u}; clear a a1 p0; intros a; simpl.
      exact (refl@{u} (Eq.concat@{u} q q0)).
    Defined.

    Definition lift_const_preserves_inv@{u} {A B: Type@{u}}
      {a a0: A} {p: eq@{u} a a0} {b b0: B} (q: eq@{u} b b0) :
      (eq@{u}
         (lift_const@{u} (Eq.inv@{u} q))
         (lift_inv@{u} (lift_const@{u} (p:=p) q))).
    Proof.
      elim p using eq_rect@{u u}; clear a a0 p; intros a; simpl.
      exact (refl@{u} (Eq.inv@{u} q)).
    Defined.

    Definition lift_concat2@{u} {A:Type@{u}} {B: A → Type@{u}}
      {a a0 a1: A}
        {p: eq@{u} a a0} {p0: eq@{u} a0 a1}
      {b: B a} {b0: B a0} {b1: B a1}
        {q q': lift@{u} B p b b0} {q0 q0': lift@{u} B p0 b0 b1}
          (α: eq@{u} q q') (α0: eq@{u} q0 q0'):
      (eq@{u} (lift_concat@{u} q q0) (lift_concat@{u} q' q0')).
    Proof.
      elim α using eq_rect@{u u}; clear q q' α; intros q; simpl.
      elim α0 using eq_rect@{u u}; clear q0 q0' α0; intros q0; simpl.
      exact (refl@{u} (lift_concat@{u} q q0)).
    Defined.

  End Lift.

  (* Both base paths and both fiber paths are inspected by the proof. *)
  Arguments lift_concat {A B a a0 a1 !base_eq !base_eq0 b b0 b1} !_ !_.

  Section LiftGroupoid.

    Universe u.
    Context {A:Type@{u}} {B: A → Type@{u}}.
    Context {a a0: A} {p: eq@{u} a a0}.
    Context {b: B a} {b0: B a0} {q: lift@{u} B p b b0}.

    Definition lift_right_unit:
      lift@{u} (λ t ↦ lift@{u} B t b b0) (Eq.inv@{u} (Eq.counit@{u} p))
        (lift_concat@{u} (base_eq0:=refl@{u} a0) q (refl@{u} b0)) q.
    Proof.
      revert b b0 q. elim p using eq_rect@{u u}. intros x b b0 q.
      exact (Eq.inv@{u} (Eq.counit@{u} q)).
    Defined.

    Definition lift_left_unit:
      lift@{u} (λ t ↦ lift@{u} B t b b0) (Eq.unit@{u} p) (lift_concat@{u} (base_eq:=refl@{u} a) (refl@{u} b) q) q.
    Proof.
      revert b b0 q. elim p using eq_rect@{u u}. intros x b b0 q.
      exact (Eq.unit@{u} q).
    Defined.

    Definition lift_linv:
      lift@{u} (λ t ↦ lift@{u} B t b0 b0) (Eq.linv@{u} p) (lift_concat@{u} (lift_inv@{u} q) q) (refl@{u} b0).
    Proof.
      revert b b0 q. elim p using eq_rect@{u u}. intros x b b0 q.
      exact (Eq.linv@{u} q).
    Defined.

    Definition lift_rinv:
      lift@{u} (λ t ↦ lift@{u} B t b b) (Eq.rinv@{u} p) (lift_concat@{u} q (lift_inv@{u} q)) (refl@{u} b).
    Proof.
      revert b b0 q. elim p using eq_rect@{u u}. intros x b b0 q.
      exact (Eq.rinv@{u} q).
    Defined.

    Context {a1 a2:A} {p0: eq@{u} a0 a1} {p1: eq@{u} a1 a2}.
    Context {b1: B a1} {b2: B a2}
            (q0: lift@{u} B p0 b0 b1) (q1: lift@{u} B p1 b1 b2).

    Definition lift_assoc:
      lift@{u} (λ s ↦ lift@{u} B s b b2) (Eq.assoc@{u} p p0 p1)
        (lift_concat@{u} q (lift_concat@{u} q0 q1)) (lift_concat@{u} (lift_concat@{u} q q0) q1).
    Proof.
      revert b b0 q a1 a2 p0 p1 b1 b2 q0 q1.
      elim p using eq_rect@{u u}. clear a a0 p. intros a b b0 q a1 a2 p0.
      revert b b0 q. elim p0 using eq_rect@{u u}. clear a a1 p0. intros a b b0 q p1.
      revert b b0 q. elim p1 using eq_rect@{u u}. clear a2 a p1. intros a b b0 q b1 b2 q0 q1.
      simpl.
      exact (Eq.assoc@{u} q q0 q1).
    Defined.

    Definition lift_assoc_inv:
      lift@{u} (λ s ↦ lift@{u} B s b b2) (Eq.inv@{u} (Eq.assoc@{u} p p0 p1))
        (lift_concat@{u} (lift_concat@{u} q q0) q1) (lift_concat@{u} q (lift_concat@{u} q0 q1)).
    Proof.
      revert b b0 q a1 a2 p0 p1 b1 b2 q0 q1. elim p using eq_rect@{u u}. clear a a0 p.
      intros a b b0 q a1 a2 p0.
      revert b b0 q a2. elim p0 using eq_rect@{u u}. clear a a1 p0.
      intros a b b0 q a2 p1.
      revert b b0 q. elim p1 using eq_rect@{u u}. clear a a2 p1.
      intros a b b0 q b1 b2 q0 q1.
      simpl.
      exact (Eq.inv@{u} (Eq.assoc@{u} q q0 q1)).
    Defined.

  End LiftGroupoid.

  (* The inverse direction of equiv_sig_eq on two pairs. *)
  Definition path@{u} {A: Type@{u}} {P: A → Type@{u}}
    {a b: A} {u: P a} {v: P b}
    (p: eq@{u} a b) (d: lift@{u} P p u v):
    (eq@{u} (pair@{u} a u) (pair@{u} b v)).
  Proof.
    revert u v d. elim p using eq_rect@{u u}. clear a b p; intros a.
    intros u v d. change (eq@{u} u v) in d. exact (ap@{u} (pair@{u} a) d).
  Defined.

  Definition ap_pr1_path@{u} {A: Type@{u}} {P: A → Type@{u}}
    {a b:A} {u: P a} {v: P b} (p: eq@{u} a b) (d: lift@{u} P p u v):
    (eq@{u} (ap@{u} pr1@{u} (path@{u} p d)) p).
  Proof.
    revert u v d. elim p using eq_rect@{u u}. clear a b p; intros a.
    intros u v d. change (eq@{u} u v) in d. simpl.
    elim d using eq_rect@{u u}. clear u v d; intros u. simpl.
    exact (refl@{u} (refl@{u} a)).
  Defined.
End Sig.

(****************)
(* Dependent ap *)
(****************)

Definition apd@{u} {A: Type@{u}} {B: A → Type@{u}} (f: ∏ (x:A), B x)
  {x y: A} (p: eq@{u} x y): (Sig.lift@{u} B p (f x) (f y)).
  Proof.
    elim p using eq_rect@{u u}; clear x y p; intros x; cbv.
    exact (refl@{u} (f x)).
Defined.

(* HoTT Book, Lemma 2.3.8. *)
  Definition lower_beta@{u} {A B: Type@{u}} (f: A → B)
    {x y: A} (p: eq@{u} x y) :
  (eq@{u} (apd@{u} (B:=(fun _ => B)) f p) (Eq.concat@{u} (transportconst@{u} p (f x)) (ap@{u} f p))).
  Proof.
    elim p using eq_rect@{u u}; clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} (f x))).
  Defined.

Definition apd_concat@{u} {A: Type@{u}} {P: A → Type@{u}} (f: ∏ a, P a)
  {a b c: A} (p: a = b) (q: b = c) :
  apd f (p · q)%_eq = Sig.lift_concat (apd f p) (apd f q).
Proof.
  revert c q. elim p using eq_rect@{u u}. clear a b p; intros a.
  intros c q. elim q using eq_rect@{u u}. clear a c q; intros a.
  simpl. refl (refl (f a)).
Defined.

Definition apd_inv@{u} {A: Type@{u}} {P: A → Type@{u}} (f: ∏ a, P a) {a b: A} (p: a = b) :
  apd f p⁻¹%_eq = Sig.lift_inv (apd f p).
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

Definition apd_const@{u} {A B: Type@{u}} (f: A → B) {a b: A} (p: a = b) :
  apd f p = Sig.lift_const (ap f p).
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

Definition apd_const_inv@{u} {A B: Type@{u}} {f: A → B} {a b: A} {p: a = b} :
  Sig.lift_const_inv (apd f p) = ap f p.
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

(**************)
(* EqIndEquiv *)
(**************)

Theorem typefamily_on_eqs_unbased_to_based@{u u0 |}:
  (∏ (A:Type@{u}) (P:∏ (x0 y0:A), ((eq@{u} x0 y0) → Type@{u0})),
    ( (∏ (x1:A), (P x1 x1 (refl@{u} x1))) → (∏ (x y:A) (p:eq@{u} x y), P x y p)))
  → (∏ (A:Type@{u}) (a:A) (Q: ∏ (b0:A), ((eq@{u} a b0) → Type@{u0})),
     ( (Q a (refl@{u} a)) → (∏ (b:A) (q: eq@{u} a b), Q b q) )).
Proof.
  intros J A a Q base_based b q.
  revert base_based. revert Q.
  (* Primitive path elimination generalizes the fixed endpoint and its family.
     J is used below only at reflexivity, with a constant motive. *)
  destruct q as [x].
  intros Q base_based.

  pose (P :=
    (λ (s t : A) (_ : eq@{u} s t) ↦ Q x (refl@{u} x))
    : ∏ s t : A, eq@{u} s t → Type@{u0}).

  assert (base_unbased : ∏ s : A, P s s (refl@{u} s)).
  { intro s. exact base_based. }

  exact (J A P base_unbased x x (refl@{u} x)).
Defined.

(* Generalizing the based family makes the case motive live at max(u,u0+1).
   The primitive case accepts that sort directly in both orientations. *)
Definition eq_dom_rect@{u u0 |} (A: Type@{u}) (a: A)
  (Q : ∏ (a0:A), (eq@{u} a a0) → Type@{u0}):
  (Q a (refl@{u} a)) → ∏ (b: A) (q: eq@{u} a b), (Q b q).
Proof.
  intros d b q. revert Q d.
  destruct q as [x]. intros Q d. exact d.
Defined.

Arguments eq_dom_rect [A] a Q _ b q.
Register eq_dom_rect as trocq.paths_ind.

Definition eq_cod_rect@{u u0 |} (A: Type@{u}) (a: A)
  (Q : ∏ (a0:A), (eq@{u} a0 a) → Type@{u0}):
  (Q a (refl@{u} a)) → ∏ (b: A) (q: eq@{u} b a), (Q b q).
Proof.
  intros d b q. revert Q d.
  destruct q as [x]. intros Q d. exact d.
Defined.

Arguments eq_cod_rect [A] a Q _ b q.
Definition eq_cod_based_rect@{u u0 |} := @eq_cod_rect@{u u0}.
Arguments eq_cod_based_rect [A] a P d y p : rename.

(* Section EqIndEquiv. *)

(*   Theorem typefamily_on_eqs_based_to_unbased@{u} {A:Type@{u}} (a:A) (Q: ∏ (b0:A), ((a = b0) → Type@{u})): *)
(*     ((Q a (refl a)) → (∏ (b:A) (q:a=b), Q b q)) *)
(*     → ∑ (P:∏ (x0 y0:A), (x0=y0 → Type@{u})), *)
(*       ((P a a (refl a)) → ∏ (x y:A) (p:x=y), P x y p). *)
(*   Proof. *)
(*     intro H. *)
(*     refine '((λ x y p ↦ ∏ k: ((x = y) → (a = y)), Q y (k p)), _). *)
(*     exact (λ d x y p k ↦ H (d (λ r ↦ r)) y (k p)). *)
(*   Defined. *)

(* End EqIndEquiv. *)

Close Scope eq_scope.
