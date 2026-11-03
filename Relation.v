Require Export HoTTM.Logic.

Section Reflexivity.

  Context {A: Type}.
  Context (R: @Relation A A).

  Definition Relation (A:Type) {B:Type} := A → B → Type.

  (* `isRefl` is used in `Reflexive` and `eq` *)
  Definition isRefl {A:Type} (R: @Relation A A)
    := ∏ (x:A), R x x.

  Class Reflexive
    := { reflexivity : isRefl R }.

  Class Irreflexive
    := { irreflexivity : ∏ (x:A), ¬ (R x x) }.

  Class LeftQuasiReflexive
    := { left_quasi_reflexivity : ∏ (x:A), (∑ (y:A), R x y) → (R x x) }.

  Class RightQuasiReflexive
    := { right_quasi_reflexivity : ∏ (y:A), (∑ (x:A), R x y) → (R y y)}.

  Class QuasiReflexive
    := { quasi_reflexivity : ∏ (x y:A), (R x y) → (R x x) × (R y y) }.

  Theorem Refl_is_QRefl : Reflexive → QuasiReflexive.
  Proof.
    intro reflexivity; elim reflexivity; unfold isRefl; intro r.
    apply Build_QuasiReflexive.
    exact (fun (x y:A) (_: R x y) => (pair (r x) (r y))).
  Defined.
  Coercion Refl_is_QRefl : Reflexive >-> QuasiReflexive.

  Theorem LQRefl_and_RQRfl_is_QRefl :
    LeftQuasiReflexive × RightQuasiReflexive → QuasiReflexive.
  Proof.
    intro H; elim H; clear H.
    intro HL; elim HL; clear HL; intro HL.
    intro HR; elim HR; clear HR; intro HR.

    apply Build_QuasiReflexive.
    exact (fun (x y:A) (Rxy: R x y) =>
             (pair (HL x (pair y Rxy)) (HR y (pair x Rxy)))).
  Qed.

  Theorem QRefl_is_LQRefl_and_RQRfl :
    QuasiReflexive → LeftQuasiReflexive × RightQuasiReflexive.
  Proof.
    intro QR; elim QR; clear QR; intro QR.

    apply pair.

    apply Build_LeftQuasiReflexive.
    exact (fun x => UnCurryD (fun y Rxy => (pr1 (QR x y Rxy)))).

    apply Build_RightQuasiReflexive.
    exact (fun y => UnCurryD (fun x Rxy => (pr2 (QR x y Rxy)))).
  Defined.

  Class CoReflexive
    := { coreflexivity : ∏ (x y:A), (R x y) → (x = y) }.

  Class BiReflexive
    := { bireflexivity : ∏ (x y:A), (x = y) ↔ (R x y) }.

(*   Goal BiReflexive → Reflexive × CoReflexive. *)
(*   Proof. *)
(*     intro BR; elim BR; clear BR; intro BR. *)
(* Abort *)
(*     apply Build_CoReflexive. *)
(*     exact (fun x y => (pr2 (BR x y))). *)
(*   Defined. *)

(*   Goal CoReflexive → BiReflexive. *)
(*   Proof. *)
(*     intro CR; elim CR; clear CR; intro CR. *)

(*     apply Build_BiReflexive. *)
(*     intros x y. *)
(*     apply pair. *)
(*     - exact (fun p => (ap (CR))) *)
End Reflexivity.

Goal ∏ {A:Type} (R: Relation A), (CoReflexive R) → (BiReflexive R).
  intros A R. cbv delta beta.
  intros coreflexive x y. apply pair.
  intro p. elim p. intro x0. (* Check (coreflexive x x). *)
Abort.

Section Symmetricity.

  Context {A: Type}.
  Context (R: @Relation A A).

  Class Symmetric
    := { symmetricity : ∏ (x y:A), (R x y) → (R y x) }.

End Symmetricity.

Section Transitivity.

  Context {A: Type}.
  Context (R: @Relation A A).

  Class Transitive
    := { transitivity : ∏ (x y z:A), (R x y) → (R y z) → (R x z) }.

End Transitivity.

Section Equivalence.

  Context {A: Type}.
  Context (R: @Relation A A).

  Class Equivalence
    := { eqv_refl  :: Reflexive R;
         eqv_sym   :: Symmetric R;
         eqv_trans :: Transitive R}.

End Equivalence.

  (* Instance eq_eqv : Equivalence. *)
  (* Check Equivalence (@eq A) := *)
  (*   {| reflexivity : refl; }. *)

Definition Asymmetric {A:Type} (R: Relation A)
  := ∏ (x y:A), (R x y) → ¬ (R y x).

Definition Antisymmetric {A:Type} (R: Relation A)
  := ∏ (x y:A), (R x y) × (R y x) → (x = y).

(* Goal ∏ {A:Type} (R: Relation A), (Asymmetric R) → (Irreflexive R). *)
(*   intros A R. cbv delta beta. *)
(*   intro asym. intro x. assert (contradiction: R x x → ¬ (R x x)). *)
(*   exact (asym x x). *)
(*   intro Rxx. apply contradiction. exact Rxx. exact Rxx. *)
(* Qed. *)

(****************)
(* Transitivity *)
(****************)

Definition Dense {A:Type} (R: Relation A)
  := ∏ (x z:A), (R x z) → ∑ (y:A), (R x y) × (R y z).

Definition Antitransitive {A:Type} (R: Relation A)
  := ∏ (x z:A), (∑ (y:A), (R x y) × (R y z)) → ¬(R x z).

(* transitivity of incomparibility *)

(* Goal ∏ {A:Type} (R: Relation A) (x z: A), *)
(*   ((R x z) → ∑ (y:A), (R x y)+(R y z)) *)
(*   → (∏ (y:A), ¬(R x y)×¬(R y z) → ¬(R x z)). *)
(* Proof. *)
(*   intros A R x z. intro H0. *)
(*   intros y H1. intros P. *)
(*   elim P. *)

(* Definition trunc (A:Type) (n: trunc_index) : (isTrunc A n) → Type. *)
(*   elim n. *)
(*   exact (fun _ => (isContr A)). *)
(*   intro k. intros Pk0 Pk1. Check (∏ (x y:A), (isTrunc (x = y) k)). *)
