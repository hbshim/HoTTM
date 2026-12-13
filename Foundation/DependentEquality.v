From HoTTM.Foundation Require Export EqualityAlgebra.
Local Open Scope eq_scope.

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
    Proof. exact (ProjectionLift.coordinate_type@{u u u} B base_eq b0 b1). Defined.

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
    Proof. exact (ProjectionLift.concat@{u u u} (p:=base_eq) (r:=base_eq0)). Defined.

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
    Proof. exact (ProjectionLift.inverse@{u u u} (p:=p)). Defined.

    (** Realization sends the small coordinates of composition and inversion
        to the corresponding operations in the fibre of the projection. *)
    Definition realize_concat {A : Type} (B : A → Type) {a b c : A}
      {p : a = b} {r : b = c} {x : B a} {y : B b} {z : B c}
      (d : lift B p x y) (e : lift B r y z) :
      @ProjectionLift.realize A B (a,x) (c,z) (p · r) (lift_concat d e) =
      Lift.compose (equality_functor (@pr1 A B))
        (@ProjectionLift.realize A B (b,y) (c,z) r e)
        (@ProjectionLift.realize A B (a,x) (b,y) p d).
    Proof.
      revert c r x y z d e. destruct p as [a]. intros c r. destruct r as [a].
      intros x y z d e. change (x = y) in d. change (y = z) in e.
      destruct d. destruct e. exact (refl _).
    Defined.

    Definition realize_inv {A : Type} (B : A → Type) {a b : A}
      {p : a = b} {x : B a} {y : B b} (d : lift B p x y) :
      @ProjectionLift.realize A B (b,y) (a,x) p⁻¹ (lift_inv d) =
      @Lift.inverse (EqGrpd (Sig.Sig A B)) (EqGrpd A) (equality_functor (@pr1 A B))
        (a,x) (b,y) p (@ProjectionLift.realize A B (a,x) (b,y) p d).
    Proof.
      revert x y d. destruct p as [a]. intros x y d. change (x = y) in d.
      destruct d. exact (refl _).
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

  (* The inverse direction of sigma_eq_equiv on two pairs. *)
  Definition eq_of_lift@{u} {A: Type@{u}} {P: A → Type@{u}}
    {a b: A} {u: P a} {v: P b}
    (p: eq@{u} a b) (d: lift@{u} P p u v):
    (eq@{u} (pair@{u} a u) (pair@{u} b v)).
  Proof.
    exact (ProjectionLift.pair_equality P p d).
  Defined.

  Definition ap_pr1_eq_of_lift@{u} {A: Type@{u}} {P: A → Type@{u}}
    {a b:A} {u: P a} {v: P b} (p: eq@{u} a b) (d: lift@{u} P p u v):
    (eq@{u} (ap@{u} pr1@{u} (eq_of_lift@{u} p d)) p).
  Proof.
    exact (ProjectionLift.projection_rule P p d).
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
