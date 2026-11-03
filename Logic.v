Require Export HoTTM.Equivalence.

(*********)
(* hProp *)
(*********)

Class hProp : Type
  := { hprop :> Type;
       isProp : ∏ (x y:hprop), x = y}.

(* Definition hProp := ∑ (A:Type), (isProp A). *)
(* Definition hProp_to_Sortclass := fun (P:hProp) => (P. hprop). *)
(* Coercion hProp_to_Sortclass : hProp >-> Sortclass. *)

(* Definition hProp_to_Type : hProp → Type. *)
(* intro S. elim S.  exact ((fun A _ => A)). *)
(* Defined. *)
(* Coercion hProp_to_Type : hProp >-> Sortclass. *)

(* Definition hProp_to_isProp : ∏ (A:hProp), isProp (pr₁ A). *)
(*   intros A. exact (pr₂ A). *)
(* Defined. *)
(* Coercion hProp_to_isProp : hProp >-> isProp. *)

(* Definition isProp_is_isContr : ∏ (A:Type), isProp (isContr A). *)
(* Proof. *)
(*   intros A. unfold isProp. unfold isContr. *)
(*   intros C₁ C₂. Check @IdSig_to_SigId. *)
(*   apply IdSig_to_SigId. *)
(*   elim C₁. elim C₂. *)
(*   intros a₁ P₁ a₂ P₂. simpl. *)
(*   assert (p : a₁ = a₂). *)
(*   exact (P₁ a₂). revert P₂. *)
(*   intros. elim p. *)
(*   elim p. *)
(*   simpl. *)
(*   refine (pair (p₁ ⁻¹) _). *)
(*   elim p₁. *)
(*   revert p₁ P₂. intro p₁. elim p₁ *)
(*   (* Goal ∏ (A B:Type) (f: A → B), isProp (biinv f). *) *)
(* (* Proof. *) *)
(* (*   intros A B f. *) *)
(* (*   unfold isProp. *) *)
(* (*   intros G. elim G. unfold isCtr. *) *)

Theorem SigToPiOnProp (P:hProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q. elim P.
  intros A iPA Q w. elim w.
  intros a qa x.
  exact (transport (iPA a x) qa).
Defined.

(****************)
(* True / False *)
(****************)

Definition InitialMap (A:Type)
  (* ex Falso Quodlibet (the law of explosion) *)
  := (fun (false : 𝟘) => (ZERO_rect (fun _ : 𝟘 => A) false)).

Notation "'¬' A" := (A → 𝟘) (at level 35, right associativity).

Definition TerminalMap (A:Type) := (fun (_:A) => (pt : 𝟙)) .

(************)
(* Negation *)
(************)

Theorem DeMorgan_NegCoprod_ProdNeg (A B:Type) : ¬ (A + B) → (¬ A) × (¬ B).
Proof. exact (fun H => (pair (fun a => (H (inl a))) (fun b => (H (inr b))))).
Defined.

Theorem DeMorgan_ProdNeg_NegCoprod (A B:Type) : (¬ A) × (¬ B) → ¬ (A + B).
Proof.
  intros H. elim H.
  intros notA notB notAorB.
  elim notAorB.
  - exact notA.
  - exact notB.
Defined.

Goal ∏ (A B:Type), qhinv (DeMorgan_NegCoprod_ProdNeg A B).
Proof.
  intros A B. unfold qhinv.
  refine '(pair (DeMorgan_ProdNeg_NegCoprod A B) _). simpl.
  apply pair.
  - unfold hunit. intros H.
    change (id (¬ (A+B)) H) with H.
    cbv. apply funext. intros AorB.
    elim AorB.
    + exact (fun a => (refl (H (inl a)))).
    + exact (fun b => (refl (H (inr b)))).
  - unfold hcounit. intros H.
    change (id (¬ A × ¬ B) H) with H.
    elim H. intros notA notB.
    cbv.
    change (fun a : A => notA a) with notA.
    change (fun b : B => notB b) with notB.
    exact (refl {| pr1 := notA; pr2 := notB |}).
Defined.

Definition DNeg (A:Type) : A → (¬ ¬ A).
Proof. exact (fun a nota => (nota a)). Defined.

Definition TNegRed (A:Type) : ¬ ¬ ¬ A → ¬ A. (* ≡ ((¬ ¬ A) → 𝟘) → (A → 𝟘) *)
(* idea: equivalent to A → ((¬ ¬ A) → 𝟘) → 𝟘 *)
Proof. exact (fun nnna a => (nnna (DNeg A a))). Defined.

Definition isDec (A:Type) := (A + ¬ A).

Definition hasDecEq (A:Type) := ∏ (x y:A), isDec (x=y).

Goal ∏ (A: Type), ((¬ ¬ (isDec A)) → (isDec A)) → (isDec A).
Proof.
  unfold isDec.
  intros A H. apply H. elim H.
  - exact (fun a => (inl a)).
  - exact (fun na => (inr na)).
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

Theorem NegIsProp : ∏ (A: Type), (isProp (¬ A)).
Proof.
  intros A.
  intros notA_0 notA_1.

  assert (N : notA_0 ∼ notA_1).
  - intros x. elim notA_0.

  - exact (funext notA_0 notA_1 N).
Defined.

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
