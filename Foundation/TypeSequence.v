From HoTTM.Foundation Require Export BasicHigherInductiveTypes.

Section SequentialColimit.
  Universes u.

  Local Notation succ := Nat.succ.
  Local Notation pair := Sig.pair.

  Local Notation TypeSeq := (Nat@{u} → Type@{u}).

  Context (X: TypeSeq).

  Local Notation TotX := (Sig@{u} Nat@{u} X).

  Context (f: forall (n:Nat@{u}), (X (n)) → (X (succ@{u} n))).

  Local Definition F (x: TotX): TotX.
  Proof. destruct x as [n xn]. exact (pair@{u} (succ@{u} n) (f n xn)). Defined.

  (* The quiver and the realization share the specified colimit level. *)
  Local Notation 𝒳 :=
    {| Quiver.obj   := TotX;
      (* each x:TotX is considered as a morphism ∈ Hom(x, F(x)) *)
       Quiver.arrow := TotX;
       Quiver.dom   := (id TotX);
       Quiver.cod   := F |}.

  Definition colimit :=
    FreeEqGrpd@{u u u} 𝒳.

  (* The legs of the canonical cocone. *)
  Definition incl (n: Nat@{u}) (x: X n): colimit :=
    @FreeEqGrpd.obj@{u u u} 𝒳 (pair@{u} n x).

  (* Compatibility of the legs with a transition, evaluated at x. *)
  Definition cocone (n: Nat@{u}) (x: X n) :=
    @FreeEqGrpd.mor@{u u u} 𝒳 (pair@{u} n x)
      : (eq@{u} (incl n x) (incl (Nat.succ@{u} n) (f n x))).

  Section Elimination.
    Universes h.

    Context (P: colimit → Type@{h}).

    Context (φ: ∏ (n:Nat@{u}) (x:X n),
                P (incl n x)).

    Context (coherence: ∏ (n:Nat@{u}) (x:X n),
                Sig.lift P (cocone n x) (φ n x)
                  (φ (succ@{u} n) (f n x))).

    Local Definition obj_method (v: TotX):
      P (@FreeEqGrpd.obj@{u u u} 𝒳 v).
    Proof.
      elim v using Sig.Sig_rect.
      intros n x. exact (φ n x).
    Defined.

    Local Definition mor_method (v: TotX):
      Sig.lift P (@FreeEqGrpd.mor@{u u u} 𝒳 v)
        (obj_method v) (obj_method (F v)).
    Proof.
      elim v using Sig.Sig_rect.
      intros n x. exact (coherence n x).
    Defined.

    Definition rect: ∏ z, P z :=
      FreeEqGrpd_rect P obj_method mor_method.

    Definition rect_beta_incl n x: rect (incl n x) = φ n x := refl _.

    Definition rect_beta_cocone n x:
      apd rect (cocone n x) = coherence n x :=
      FreeEqGrpd_compt1 P obj_method mor_method (pair@{u} n x).
  End Elimination.

  Section Recursion.
    Universe m.
    Context (B : Type@{m}) (φ : ∏ n, X n → B)
      (coherence : ∏ n x, φ n x = φ (succ@{u} n) (f n x)).

    Definition rec : colimit → B :=
      rect (λ _ ↦ B) φ (λ n x ↦
        (transportconst (cocone n x) (φ n x) · coherence n x)%_eq).

    Definition rec_beta_incl n x : rec (incl n x) = φ n x := refl _.

    Definition rec_beta_cocone n x : ap rec (cocone n x) = coherence n x.
    Proof.
      apply (Eq.lcancel (transportconst (cocone n x) (φ n x))).
      lhs (apd rec (cocone n x)).
      - inverse. exact (lower_beta rec (cocone n x)).
      - exact (rect_beta_cocone (λ _ ↦ B) φ _ n x).
    Defined.
  End Recursion.
End SequentialColimit.

Arguments incl {X f} n x.
Arguments cocone {X f} n x.
Arguments rect {X f} P φ coherence z.
Arguments rec {X f} B φ coherence z.

(* For a cocone with legs i and compatibility g, nullhomotopies of the
   transitions contract every stage to i zero (a zero). Their naturality
   along g is the dependent cocone condition for this contraction. *)
Section Contraction.
  Universe u.
  Context {X : Nat@{u} → Type@{u}} (f : ∏ n, X n → X (Nat.succ n))
    {T : Type} (i : ∏ n, X n → T)
    (g : ∏ n x, i n x = i (Nat.succ n) (f n x))
    (a : ∏ n, X n) (h : ∏ n x, f n x = a (Nat.succ n)).
  Let c := i Nat.zero (a Nat.zero).
  Local Definition to_F n x : i n x = i (Nat.succ n) (a (Nat.succ n)) :=
    (g n x · ap (i (Nat.succ n)) (h n x))%_eq.
  Local Fixpoint anchor n : i n (a n) = c :=
    match n with
    | Nat.zero => refl c
    | Nat.succ k => ((to_F k (a k))⁻¹ · anchor k)%_eq
    end.
  Definition stage_contraction n x : i n x = c := (to_F n x · anchor (Nat.succ n))%_eq.
  Local Definition at_anchor n : stage_contraction n (a n) = anchor n.
  Proof.
    unfold stage_contraction. cbn [anchor].
    pose (p := to_F n (a n)).
    exact (Eq.assoc p p⁻¹%_eq (anchor n) · rwhisker (Eq.rinv p) (anchor n) · Eq.unit (anchor n))%_eq.
  Defined.
  Local Definition slide {Y : Type} (j : Y → T) (q : ∏ y, j y = c)
    {b d : Y} (p : b = d) : (ap j p · q d)%_eq = q b.
  Proof.
    elim p. intro x.
    exact (Eq.unit (q x)).
  Defined.
  Definition stage_contraction_natural n x : stage_contraction n x = (g n x · stage_contraction (Nat.succ n) (f n x))%_eq :=
    ((Eq.assoc _ _ _)⁻¹ · lwhisker (g n x)
      (lwhisker (ap (i (Nat.succ n)) (h n x)) (at_anchor (Nat.succ n))⁻¹%_eq ·
       slide (i (Nat.succ n)) (stage_contraction (Nat.succ n)) (h n x))%_eq)%_eq.
End Contraction.

Definition lift_eq_to_center {T : Type} {a b c : T} (p : a = b) {q : a = c} {r : b = c}
  (h : q = (p · r)%_eq) : Sig.lift (λ z ↦ z = c) p q r.
Proof.
  revert q r h. elim p using eq_rect. intros x q r h.
  exact (h · Eq.unit r)%_eq.
Defined.

Definition contract_null_sequence@{u |} {X : Nat@{u} → Type@{u}} (f : ∏ n, X n → X (Nat.succ n))
  (a : ∏ n, X n) (h : ∏ n x, f n x = a (Nat.succ n)) : is_contractible (colimit X f).
Proof.
  pose (i := @incl X f). pose (g := @cocone X f).
  refine '(@Sig.pair _ (λ c ↦ ∏ z, c = z) (i Nat.zero (a Nat.zero))
    (λ z ↦ (rect (λ t ↦ t = i Nat.zero (a Nat.zero)) (stage_contraction f i g a h) _ z)⁻¹%_eq)).
  exact (λ n x ↦ lift_eq_to_center (g n x) (stage_contraction_natural f i g a h n x)).
Defined.

(* Dependent induction on a sum over a sequential colimit. The point
   transport is the transition in the sequence of total spaces. The
   stages of X can be smaller than the colimit on which P is defined. *)
Section FiberInduction.
  Universes u h.
  Constraint u <= h.
  Context {X : Nat@{u} → Type@{u}} (f : ∏ n, X n → X (Nat.succ n))
    (P : colimit@{h} X f → Type).
  Definition total_stage n := ∑ x : X n, P (@incl@{h} X f n x).
  Definition total_f n (v : total_stage n) : total_stage (Nat.succ n) :=
    (f n v.1, transport P (cocone n v.1) v.2).
  Definition total_incl n (v : total_stage n) : ∑ z, P z :=
    (@incl@{h} X f n v.1,v.2).
  (* Compatibility of the total-space legs over the base cocone. *)
  Definition total_cocone n (v : total_stage n) :
    total_incl n v = total_incl (Nat.succ n) (total_f n v) :=
    Sig.eq_of_lift (cocone n v.1) (refl _).
  Definition total_rect (Q : (∑ z, P z) → Type)
    (point : ∏ n v, Q (total_incl n v))
    (coherence : ∏ n v, Sig.lift Q (total_cocone n v) (point n v) (point (Nat.succ n) (total_f n v)))
    (v : ∑ z, P z) : Q v.
  Proof.
    elim v using Sig.Sig_rect. intro z.
    refine '(@rect X f (λ t ↦ ∏ r : P t, Q (t,r)) _ _ z).
    - intros n x r. exact (point n (x,r)).
    - intros n x. apply (Equiv.map (lift_forall_equiv (B:=P) (C:=Q) (p:=cocone n x))).
      intros r s d. change (transport P (cocone n x) r = s) in d.
      elim d using eq_dom_rect.
      exact (coherence n (x,r)).
  Defined.
End FiberInduction.
