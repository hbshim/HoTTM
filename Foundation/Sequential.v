From HoTTM.Foundation Require Export FreeEqGrpd.

Local Set Universe Minimization ToSet.
Local Set Printing Universes.

Section SequentialColimit.
  Universes u.

  Context (X: Nat@{u} → Type@{u}).
  Context (step: forall (n:Nat@{u}), (X n) → (X (Nat.succ@{u} n))).

  Local Notation Obj := (Sig@{u} Nat@{u} X).

  Local Definition next (v: Obj): Obj :=
      (Sig.pair@{u}
       (Nat.succ@{u} (Sig.pr1@{u} v))
       (step (Sig.pr1@{u} v) (Sig.pr2@{u} v))).

  (* The graph and the realization share the specified colimit level. *)
  Local Notation D := (Graph.make@{u u} Obj Obj (id Obj) next).

  Definition colimit :=
    FreeEqGrpd@{u u u} D.

  Definition incl (n: Nat@{u}) (x: X n): colimit :=
    @FreeEqGrpd.obj@{u u u} D (n,x).

  Definition glue (n: Nat@{u}) (x: X n):
    (incl n x) = incl (Nat.succ@{u} n) (step n x) :=
    @FreeEqGrpd.mor@{u u u} D (n,x).

  Section Elimination.
    Universes h.

    Context (P: colimit → Type@{h}).

    Context (f: ∏ (n:Nat@{u}) (x:X n),
                P (incl n x)).

    Context (line: ∏ (n:Nat@{u}) (x:X n),
                Sig.lift P (glue n x) (f n x)
                  (f (Nat.succ@{u} n) (step n x))).

    Local Definition obj_method (v: Obj):
      P (@FreeEqGrpd.obj@{u u u} D v).
    Proof.
      elim v using Sig.Sig_rect.
      intros n x. exact (f n x).
    Defined.

    Local Definition mor_method (v: Obj):
      Sig.lift P (@FreeEqGrpd.mor@{u u u} D v)
        (obj_method v) (obj_method (next v)).
    Proof.
      elim v using Sig.Sig_rect.
      intros n x. exact (line n x).
    Defined.

    Definition rect: ∏ z, P z :=
      FreeEqGrpd_rect P obj_method mor_method.

    Definition rect_beta_glue n x:
      apd rect (glue n x) = line n x :=
      FreeEqGrpd_compt1 P obj_method mor_method (n,x).
  End Elimination.
End SequentialColimit.

Arguments incl {X step} n x.
Arguments glue {X step} n x.
Arguments rect {X step} P f line z.

(* For any realization of this sequence, a nullhomotopy of each transition
   gives compatible contractions at the stages. No choice of higher
   compatibility between the nullhomotopies is needed. *)
Section Contraction.
  Universe u.
  Context {X : Nat@{u} → Type@{u}} (step : ∏ n, X n → X (Nat.succ n))
    {T : Type} (i : ∏ n, X n → T)
    (g : ∏ n x, i n x = i (Nat.succ n) (step n x))
    (a : ∏ n, X n) (h : ∏ n x, step n x = a (Nat.succ n)).
  Let c := i Nat.zero (a Nat.zero).
  Local Definition to_next n x : i n x = i (Nat.succ n) (a (Nat.succ n)) :=
    (g n x · ap (i (Nat.succ n)) (h n x))%_eq.
  Local Fixpoint anchor n : i n (a n) = c :=
    match n with
    | Nat.zero => refl c
    | Nat.succ k => ((to_next k (a k))⁻¹ · anchor k)%_eq
    end.
  Definition cone_path n x : i n x = c := (to_next n x · anchor (Nat.succ n))%_eq.
  Local Definition at_anchor n : cone_path n (a n) = anchor n.
  Proof.
    unfold cone_path. cbn [anchor].
    pose (p := to_next n (a n)).
    exact (Eq.assoc p p⁻¹%_eq (anchor n) · rwhisker (Eq.rinv p) (anchor n) · Eq.unit (anchor n))%_eq.
  Defined.
  Local Definition slide {Y : Type} (j : Y → T) (q : ∏ y, j y = c)
    {b d : Y} (p : b = d) : (ap j p · q d)%_eq = q b.
  Proof.
    elim p. intro x.
    exact (Eq.unit (q x)).
  Defined.
  Definition cone_natural n x : cone_path n x = (g n x · cone_path (Nat.succ n) (step n x))%_eq :=
    ((Eq.assoc _ _ _)⁻¹ · lwhisker (g n x)
      (lwhisker (ap (i (Nat.succ n)) (h n x)) (at_anchor (Nat.succ n))⁻¹%_eq ·
       slide (i (Nat.succ n)) (cone_path (Nat.succ n)) (h n x))%_eq)%_eq.
End Contraction.

Definition cone_lift {T : Type} {a b c : T} (p : a = b) {q : a = c} {r : b = c}
  (h : q = (p · r)%_eq) : Sig.lift (λ z ↦ z = c) p q r.
Proof.
  revert q r h. elim p using eq_rect. intros x q r h.
  exact (h · Eq.unit r)%_eq.
Defined.

Definition contract_null_sequence@{u |} {X : Nat@{u} → Type@{u}} (step : ∏ n, X n → X (Nat.succ n))
  (a : ∏ n, X n) (h : ∏ n x, step n x = a (Nat.succ n)) : contr_pred (colimit X step).
Proof.
  pose (i := @incl X step). pose (g := @glue X step).
  refine '(@Sig.pair _ (λ c ↦ ∏ z, c = z) (i Nat.zero (a Nat.zero))
    (λ z ↦ (rect (λ t ↦ t = i Nat.zero (a Nat.zero)) (cone_path step i g a h) _ z)⁻¹%_eq)).
  exact (λ n x ↦ cone_lift (g n x) (cone_natural step i g a h n x)).
Defined.

(* Dependent induction on a sum over a sequential colimit. The point
   transport is the transition in the sequence of total spaces. The
   stages of X can be smaller than the colimit on which P is defined. *)
Section FiberInduction.
  Universes u h.
  Constraint u <= h.
  Context {X : Nat@{u} → Type@{u}} (step : ∏ n, X n → X (Nat.succ n))
    (P : colimit@{h} X step → Type).
  Definition total_stage n := ∑ x : X n, P (@incl@{h} X step n x).
  Definition total_step n (v : total_stage n) : total_stage (Nat.succ n) :=
    (step n v.1, transport P (glue n v.1) v.2).
  Definition total_incl n (v : total_stage n) : ∑ z, P z :=
    (@incl@{h} X step n v.1,v.2).
  Definition total_glue n (v : total_stage n) :
    total_incl n v = total_incl (Nat.succ n) (total_step n v) :=
    Sig.path (glue n v.1) (refl _).
  Definition total_rect (Q : (∑ z, P z) → Type)
    (point : ∏ n v, Q (total_incl n v))
    (line : ∏ n v, Sig.lift Q (total_glue n v) (point n v) (point (Nat.succ n) (total_step n v)))
    (v : ∑ z, P z) : Q v.
  Proof.
    elim v using Sig.Sig_rect. intro z.
    refine '(@rect X step (λ t ↦ ∏ r : P t, Q (t,r)) _ _ z).
    - intros n x r. exact (point n (x,r)).
    - intros n x. apply (eqv (lift_forall_equiv (B:=P) (C:=Q) (p:=glue n x))).
      intros r s d. change (transport P (glue n x) r = s) in d.
      elim d using eq_dom_rect.
      exact (line n (x,r)).
  Defined.
End FiberInduction.
