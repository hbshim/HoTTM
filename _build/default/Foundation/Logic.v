Require Export HoTTM.Equivalence HoTTM.Infra.Datatypes.

(****************)
(* True / False *)
(****************)

Definition InitialMap (A:Type)
  (* ex Falso Quodlibet (the law of explosion) *)
  := (fun (false : 𝟘) => (ZERO_rect (fun _ : 𝟘 => A) false)).

Ltac2 contradiction0 (p : constr option) :=
  match p with
  | None => apply InitialMap
  | Some p => exact (InitialMap _ $p)
  end.

Ltac2 Notation "contradiction" p(opt(constr)) :=
  contradiction0 p.

Definition TerminalMap (A:Type) := (fun (_:A) => (pt : 𝟙)) .

(*********)
(* hProp *)
(*********)

Definition hPropPred (A:Type) := ∏ (x y:A), x = y.

Class hProp : Type
  := { hprop :> Type;
       isProp : (hPropPred hprop)}.

Theorem SigOnPropToPi (P:hProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q. elim P.
  intros A iPA Q w. elim w.
  intros a qa x.
  exact (transport (iPA a x) qa).
Defined.

Theorem negProp : Type → hProp.
Proof.
  intros A. refine '{| hprop := (A→𝟘) |}.
  intros notA notA0.
  apply funext.
  intros a.
  contradiction (notA a).
Defined.

Notation "'¬' A" := (negProp A) (at level 35, right associativity).

Definition and (A B:hProp) : hProp.
Proof. refine '{| hprop := A×B |}. unfold hPropPred.
       intros x. elim x. intros x1 x2.
       intros y. elim y. intros y1 y2.

  ∑ (p: hPropPred (A×B)), {| hprop := (A×B); isProp := p |}.

Definition or (A B:hProp) : hProp.
Proof. refine '{| hprop := (A+B) |}. unfold hPropPred.
       intros [a0 | b0] [a1 | b1].
       - exact (ap (fun x => inl x) (@isProp A a0 a1)).
       - Abort.

(************)
(* Negation *)
(************)

Theorem deMorgan_NegCoprod (A B:Type): ((A + B)→𝟘) = (A→𝟘) × (B→𝟘).
Proof.
  apply ua. unfold hEquivalence.
  refine '(pair _ _).
  - exact (fun H => (pair (fun a => (H (inl a))) (fun b => (H (inr b))))).
  - simpl. apply qhinv_to_ishae. unfold qhinv.
    refine '(pair _ _).
    + intros H. elim H. intros notA notB notAorB. elim notAorB.
      exact notA. exact notB.
    + simpl. apply pair.
      * unfold hunit. intros H.
        change (id ((A+B)→𝟘) H) with H.
        cbv. apply funext. intros AorB.
        elim AorB.
        -- exact (fun a => (refl (H (inl a)))).
        -- exact (fun b => (refl (H (inr b)))).
      * unfold hcounit.  intros H. unfold compose.
        change (id (¬ A × ¬ B) H) with H. cbv.
        elim H. intros notA notB.
        change (fun a : A => notA a) with notA.
        change (fun b : B => notB b) with notB.
        exact (refl {| pr1 := notA; pr2 := notB |}).
Defined.

Definition DNeg {A:Type} : A → ((A→𝟘)→𝟘).
Proof. exact (fun a nota => (nota a)). Defined.

Definition TNegRed {A:Type} : (((A→𝟘)→𝟘)→𝟘) → (A→𝟘).
Proof. exact (fun nnna a => (nnna (DNeg a))). Defined.

Definition isDec : hProp → hProp.
Proof.
  intros A.
  refine '{| hprop := A + (¬ A) |}.
  intros [a | na] [b | nb].
  - exact (ap (fun x => inl x) (@isProp A a b)).
  - contradiction (nb a).
  - contradiction (na b).
  - exact (ap (fun x => inr x) (@isProp (¬ A) na nb)).
Defined.

Definition hasDecEq (A:Type) (p:∏ (x y:A), (hPropPred (x=y))) :=
  ∏ (x y:A), isDec {| hprop := (x = y); isProp := (p x y) |}.

Goal ∏ (A: Type), ((¬ ¬ (isDec A)) → (isDec A)) → (isDec A).
Proof.
  unfold isDec.
  intros A H. apply H. elim H.
  - exact (fun a => (DNeg (inl a))).
  - exact (fun na => (DNeg (inr na))).
  - intros H0. apply H0.

(* the Law of Excluded Middle *)
Axiom LEM : ∏ (P: hProp), isDec P.

Definition DNE (P: hProp): (¬ ¬ P) → P.
Proof.
  pose (H:= LEM P).
  unfold isDec in H. elim H.
  - exact (fun p _ => p).
  - intros np nnp. elim nnp. exact np.
Defined.

Theorem LEMtoDNE : ∏ (A: Type), (LEM A) → (DNE A).
  cbv delta. cbv beta.
  intros A LEMA DNEA.
  elim LEMA.
  - intros a dda. exact a.
  - intros da dda. elim dda. exact da.
  - exact DNEA.
Defined.

Goal ∏ (A B: Type), (isProp A) → (isProp B) → (isProp (A + B)).
Proof.
  intros A B. intros ipa ipb.
  intros x y.
  elim x.
  - intro x0. elim y. intro y0.
    assert (xyA: x0=y0). exact (ipa x0 y0). exact (ap inl xyA).
    (*   ∏ b : B, inl x0 = inr b *) Abort.

Theorem LEMIsProp : ∏ {A: Type}, (isProp A) → (isProp (A + ¬ A)).
Proof.
  intro A.

  assert (H0 : isProp (¬ A)).
  exact (NegIsProp A).

  (* H1: isProp A *) intro H1.
  (* let (x:A+¬A) *) intro x.
  elim x.
  (* case 1: x ≡ (inl a) *)
  - intros a y.
    (* (a:A),(y:A+¬A) *) elim y.
    (* case 1-1: y ≡ (inl b) *)
    intro b. assert (H2: a = b). exact (H1 a b).
    exact (ap inl H2).
    (* case 1-2: y ≡ (inr nota) *)
    intro nota. (* (a:A),(nota:¬ A) ⊢ (nota a):𝟘 *) elim nota. exact a.
  (* case 2: x ≡ (inr nota) *)
  - intro nota. intro y. elim y.
    (* case 2-1: y ≡ (inl b) *)
    intro b. (* (nota:¬ A),(b:A) ⊢ (nota b):𝟘  *) elim nota. exact b.
    (* case 2-2: y ≡ (inr notb) *)
    intro notb. assert (H2: nota = notb). exact (H0 nota notb).
    exact (ap inr H2).
Defined.

Definition Transposition {A B:Type} (f: A → B) (notB: ¬ B) (a: A)
  := (notB (f a)).

Theorem DNEtoLEM : ∏ (A: Type), (isProp A) → DNE (A + ¬ A) → LEM A.
Proof.
  intros A H0.
  assert (H1 : isProp (A + ¬A)).
  exact (LEMIsProp H0).
  unfold DNE. intro H2.

  assert (DNE : ¬ ¬ (A + (¬ A)) → (A + (¬ A))).
  exact (H2 H1). clear H1 H2.

  unfold LEM.
  intro H00. apply DNE.

  intros notDecidableA.
  assert (contradiction : (¬ A) × (¬ (¬ A))).
  exact (DeMorgan_NegCoprod_ProdNeg A (¬ A) notDecidableA).

  exact ((pr2 contradiction) (pr1 contradiction)).
Defined.

Definition ArrowIntro (A B:Type) (a: A)
  := (fun (_: B) => a).

Definition SCombinator {A B C: Type} (f : A → (B → C)) (g : A → B)
  := (fun (a:A) => ((f a) (g a))).

Definition NonContradiction (A:Type) (a: A) (nota: ¬ A) := (nota a).

Theorem ONEisProp : isProp 𝟙.
  intros x. elim x. intro y. elim y. exact (refl pt).
Defined.

Theorem ZEROisProp : isProp 𝟘.
  intros x. elim x.
Defined.

Definition InhabitanceIsNotZero (A:Type) (a:A) (false:𝟘)
  := (ZERO_rect (fun (_:𝟘) => 𝟘) false).

Theorem TrueFalseDuality : (𝟘 ↔ ¬ 𝟙) × (¬ 𝟘 ↔ 𝟙).
  apply pair.
  - unfold isLogicalEquiv.
    apply pair.
    + exact (InitialMap (¬ 𝟙)).
    + exact (fun (notone : (¬ 𝟙)) => (notone pt)).
  - unfold isLogicalEquiv.
    apply pair.
    + exact (TerminalMap (¬ 𝟘)).
    + exact (InhabitanceIsNotZero 𝟙).
Defined.

Theorem DeMorgan_NegProd_CoprodNeg :
  ∏ (A B:Type), isProp A → (LEM A) → ¬ (A × B) → (¬ A) + (¬ B).
Proof.
  unfold LEM.
  intros A B PA LEMA H.
  assert (DECA: A+¬A). exact (LEMA PA).
  clear PA LEMA.

  elim DECA.
  - exact (fun (a:A) => (inr (fun (b:B) => (H (pair a b))))).

  - exact (fun (nota: ¬ A) => (inl nota)).
Defined.

Theorem DeMorgan_CoprodNeg_NegProd : ∏ (A B: Type), (¬ A) + (¬ B) → ¬ (A × B).
Proof.
  intros A B H ab.
  elim H.
  - exact (DoubleNeg (pr1 ab)).
  - exact (DoubleNeg (pr2 ab)).
Defined.

Theorem NegSigma_PiNeg : ∏ (A:Type) (B: A → Type),
    ¬ (∑ (x:A), B x) → ∏ (x:A), ¬ (B x).
(* If there is no possible fiber, all fibers are impossible. *)
Proof.
  intros A B H0. intros x y. exact (H0 (pair x y)).
Defined.

Theorem NegPi_SigmaNeg : ∏ (A:Type) (B: A → Type),
    (isProp A) (* → (∏ (x:A), isProp (B x)) *)
    → (LEM A) (* → (∏ (x:A), LEM (B x)) *)
    → ¬ (∏ (x:A), B x) → ∑ (x:A), ¬ (B x).
(* If not every fibers are possible, there is an impossible fiber. *)
Proof.
  intros A B PA (* PB *) LEMA (* LEMB *).

  assert (DECA : A + ¬ A). apply (LEMA PA).
  (* assert (DECB : ∏ (x:A), (B x) + ¬ (B x)). *)
  (* exact (fun (x:A) => LEMB x (PB x)). *)
  clear LEMA (* LEMB *).

  intro H.
  elim DECA.
  - intros a. (* elim (DECB a). *)
    (* + intro b. *)
    refine (pair a _). intro notb.
      elim H.
      exact (fun (x:A) => transport (PA a x) notb).
    (* + exact (fun (notb: ¬ B a) => (pair a notb)). *)
  - intro nota.
    elim H.
    intro x.
    elim nota.
    exact x.
Defined.

Theorem PiNeg_NegSigma : ∏ (A:Type) (B: A → Type),
    (∏ (x:A), ¬ (B x)) → ¬ (∑ (x:A), B x).
(* If every fiber is impossible, a witnessed fiber is impossible. *)
Proof.
  intros A B H s.
  elim s.
  exact (fun (x:A) (b : B x) => (H x b)).
Defined.

Theorem SigmaNeg_NegPi : ∏ (A:Type) (B: A → Type),
    (∑ (x:A), ¬ (B x)) → ¬ (∏ (x:A), B x).
(* If there is an impossible fiber, not every fiber is possible. *)
Proof.
  intros A B s f.
  elim s.
  exact (fun (x:A) (notb : ¬ B x) => (notb (f x))).
Defined.

Section DependentQuantifiers.

  Context {A:Type}.
  Context {B: A → Type}.

  Section Distribution.
    Context {C: A → Type }.

    Goal (∏ (x:A), (B x) → (C x)) → ((∏ (x:A), (B x)) → (∏ (x:A), (C x))).
    Proof.
      intros F f. exact (fun x => F x (f x)).
    Defined.

  End Distribution.

  Definition UnCurryDN {C: A → Type } :
    ((∏ (x:A), B x) → (∏ (x:A), C x)) → (∏ (z: ∑ (x:A), B x), C (pr1 z)).
  Proof.
    intros F.
    intro z; elim z.
    intros a b. Abort.

    Definition CurryDD {C: (∑ (x:A), (B x)) → Type} :
      (∏ (z: ∑ (x:A), B x), (C z)) → (∏ (x:A) (y: B x), C (pair x y)).
  Proof.
    intros f. exact (fun x y => (f (pair x y))).
  Defined.

  Definition UnCurryDD {C: (∑ (x:A), (B x)) → Type} :
    (∏ (x:A), ∏ (y: B x), C (pair x y)) → (∏ (z: ∑ (x:A), B x), (C z)).
  Proof.
    intros f z.
    elim z.
    exact (fun a b => f a b).
  Defined.

End DependentQuantifiers.

Section NonDependentQuantifiers.

  Context {A B:Type}.

  Section Currying.

    Context {C: A × B → Type}.

    Definition Curry : (∏ (z : A × B), (C z)) → (∏ (a:A) (b:B), C (pair a b)).
    Proof.
      intros f. exact (fun a b => (f (pair a b))).
    Defined.

    Definition UnCurry : (∏ (a:A) (b:B), C (pair a b)) → (∏ (z : A × B), (C z)).
    Proof.
      intros f z. elim z. exact (fun a b => (f a b)).
    Defined.

  End Currying.

End NonDependentQuantifiers.
