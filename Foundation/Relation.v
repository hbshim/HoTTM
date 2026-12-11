From HoTTM.Foundation Require Export NaturalNumber.

Import Sig.

Definition Relation@{u u0} (A:Type@{u}) (B:Type@{u}) :=
  A → B → Type@{u0}.

Prod Inductive rel_pair@{u u0 | u <= u0}
  {A B:Type@{u}} (R: Relation@{u u} A B): Type@{u0} :=
  make { dom: A;
         cod: B;
         witness: (R dom cod) }.

Arguments rel_pair.dom {_ _ _} _.
Arguments rel_pair.cod {_ _ _} _.
Arguments rel_pair.witness {_ _ _} _.

Definition rel_hom@{u u0 | u <= u0}
  {A:Type@{u}} (R: Relation@{u u} A A): Type@{u0} :=
  @rel_pair@{u u0} A A R.

Prod Inductive Reflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    witness: (∏ (x:type), relation x x);
  }.

Definition Eq: Type → Reflexive_Relation.
Proof.
  intros A.
  construct.
  - exact A.
  - unfold Relation. exact (@eq A).
  - intros. simpl. refl x.
Defined.

(* Equality between types is the instance on a universe. *)
Check (refl (Eq Type) :
  Eq Type = {| Reflexive_Relation.type := Type;
               Reflexive_Relation.relation := @eq Type;
               Reflexive_Relation.witness := fun X => refl X |}).

Section RelationPredicates.

  Context {A:Type} (R: @Relation A A).

  Definition reflexive := Reflexive_Relation.pred A R.

  Definition irreflexive := (¬ (∑ (x:A), R x x)).

  Definition left_quasi_reflexive := (∏ (x:A), (∑ (y:A), R x y) → R x x).

  Definition right_quasi_reflexive := (∏ (y:A), (∑ (x:A), R x y) → R y y).

  Definition quasi_reflexive := (∏ (x y:A), (R x y) → (R x x) × (R y y)).

  Definition coreflexive := (∏ (x y:A), (R x y) → (x = y)).

  Definition bireflexive := ∏ (x y:A), (x = y) ↔ (R x y).

  Definition symmetric := (∏ (x y:A), R x y → R y x).

  Definition assymetric := (∏ (x y:A), (R x y) → ¬ (R y x)).

  Definition antisymmetric := (∏ (x y:A), (R x y) × (R y x) → (x = y)).

  Definition transitive := (∏ (x y z:A), (R x y) → (R y z) → (R x z)).

  Definition antitransitive := (∏ (x z:A), (∑ (y:A), (R x y) × (R y z)) → ¬(R x z)).

  Definition dense := (∏ (x z:A), (R x z) → ∑ (y:A), (R x y) × (R y z)).

End RelationPredicates.

Prod Inductive Irreflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    irreflexivity: irreflexive relation;
  }.

Prod Inductive Left_Quasi_Reflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    left_quasi_reflexivity: left_quasi_reflexive relation;
  }.

Prod Inductive Right_Quasi_Reflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    right_quasi_reflexivity: right_quasi_reflexive relation;
  }.

Prod Inductive Quasi_Reflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    quasireflexivity: quasi_reflexive relation;
  }.

Prod Inductive CoReflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    coreflexivity: coreflexive relation;
  }.

Prod Inductive BiReflexive_Relation :=
  { type: Type;
    relation: Relation type type;
    bireflexivity: bireflexive relation;
  }.

Prod Inductive Symmetric_Relation :=
  { type: Type;
    relation: Relation type type;
    symmetricity: symmetric relation;
  }.

Prod Inductive Assymetric_Relation :=
  { type: Type;
    relation: Relation type type;
    assymetricity: assymetric relation;
  }.

Prod Inductive Antisymmetric_Relation :=
  { type: Type;
    relation: Relation type type;
    antisymmetricity: antisymmetric relation;
  }.

Prod Inductive Transitive_Relation :=
  { type: Type;
    relation: Relation type type;
    transitivity: transitive relation;
  }.

Prod Inductive AntiTransitive_Relation :=
  { type: Type;
    relation: Relation type type;
    antitransitivity: antitransitive relation;
  }.

Prod Inductive Dense_Relation :=
  { type: Type;
    relation: Relation type type;
    density: dense relation;
  }.

Section Reflexivity.

  Context {A: Type}.
  Context (R: @Relation A A).


  Inductive Reflexive : Type :=
  | Build_Reflexive (reflexivity : Reflexive_Relation.pred A R).

  Definition reflexivity (r : Reflexive) : Reflexive_Relation.pred A R :=
    match r with Build_Reflexive f => f end.

  Inductive Irreflexive : Type :=
  | Build_Irreflexive (irreflexivity : ∏ (x:A), ¬ (R x x)).

  Definition irreflexivity (r : Irreflexive) :=
    match r with Build_Irreflexive f => f end.

  Inductive LeftQuasiReflexive : Type :=
  | Build_LeftQuasiReflexive (left_quasi_reflexivity : Left_Quasi_Reflexive_Relation.pred A R).

  Definition left_quasi_reflexivity (r : LeftQuasiReflexive) :=
    match r with Build_LeftQuasiReflexive f => f end.

  Inductive RightQuasiReflexive : Type :=
  | Build_RightQuasiReflexive (right_quasi_reflexivity : Right_Quasi_Reflexive_Relation.pred A R).

  Definition right_quasi_reflexivity (r : RightQuasiReflexive) :=
    match r with Build_RightQuasiReflexive f => f end.

  Inductive QuasiReflexive : Type :=
  | Build_QuasiReflexive (quasi_reflexivity : Quasi_Reflexive_Relation.pred A R).

  Definition quasi_reflexivity (r : QuasiReflexive) :=
    match r with Build_QuasiReflexive f => f end.

  Theorem Refl_is_QRefl : Reflexive → QuasiReflexive.
  Proof.
    intro r. apply Build_QuasiReflexive.
    intros x y _. exact (reflexivity r x, reflexivity r y).
  Defined.
  Coercion Refl_is_QRefl : Reflexive >-> QuasiReflexive.

  Theorem LQRefl_and_RQRfl_is_QRefl :
    LeftQuasiReflexive × RightQuasiReflexive → QuasiReflexive.
  Proof.
    intros [left right].
    exact (Build_QuasiReflexive (fun x y r =>
      (left_quasi_reflexivity left x (y, r), right_quasi_reflexivity right y (x, r)))).
  Defined.

  Theorem QRefl_is_LQRefl_and_RQRfl :
    QuasiReflexive → LeftQuasiReflexive × RightQuasiReflexive.
  Proof.
    intro r. set (q := quasi_reflexivity r).
    exact (Build_LeftQuasiReflexive (fun x z => (q x z.1 z.2).1),
           Build_RightQuasiReflexive (fun y z => (q z.1 y z.2).2)).
  Defined.

  Inductive CoReflexive : Type :=
  | Build_CoReflexive (coreflexivity : CoReflexive_Relation.pred A R).

  Definition coreflexivity (r : CoReflexive) :=
    match r with Build_CoReflexive f => f end.

  Inductive BiReflexive : Type :=
  | Build_BiReflexive (bireflexivity : BiReflexive_Relation.pred A R).

  Definition bireflexivity (r : BiReflexive) :=
    match r with Build_BiReflexive f => f end.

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

Arguments reflexivity {A R} r.
Arguments irreflexivity {A R} r.
Arguments left_quasi_reflexivity {A R} r.
Arguments right_quasi_reflexivity {A R} r.
Arguments quasi_reflexivity {A R} r.
Arguments coreflexivity {A R} r.
Arguments bireflexivity {A R} r.

(* Coreflexivity alone does not imply bireflexivity: the empty relation on
   an inhabited type is coreflexive but is not reflexive. *)

Section Symmetricity.

  Context {A: Type}.
  Context (R: @Relation A A).

  Inductive Symmetric : Type :=
  | Build_Symmetric (symmetricity : Symmetric_Relation.pred A R).

  Definition symmetricity (r : Symmetric) :=
    match r with Build_Symmetric f => f end.

End Symmetricity.

Arguments symmetricity {A R} r.

Section Transitivity.

  Context {A: Type}.
  Context (R: @Relation A A).

  Inductive Transitive : Type :=
  | Build_Transitive (transitivity : Transitive_Relation.pred A R).

  Definition transitivity (r : Transitive) :=
    match r with Build_Transitive f => f end.

End Transitivity.

Arguments transitivity {A R} r.

Section Equivalence.

  Context {A: Type}.
  Context (R: @Relation A A).

  Inductive Equivalence : Type :=
  | Build_Equivalence (eqv_refl : Reflexive R) (eqv_sym : Symmetric R) (eqv_trans : Transitive R).

  Definition eqv_refl (e : Equivalence) : Reflexive R :=
    match e with Build_Equivalence r _ _ => r end.

  Definition eqv_sym (e : Equivalence) : Symmetric R :=
    match e with Build_Equivalence _ s _ => s end.

  Definition eqv_trans (e : Equivalence) : Transitive R :=
    match e with Build_Equivalence _ _ t => t end.

End Equivalence.

Arguments eqv_refl {A R} e.
Arguments eqv_sym {A R} e.
Arguments eqv_trans {A R} e.

(* Definition eq_eqv {A : Type} : Equivalence (@eq A) :=
     Build_Equivalence (@eq A) (Build_Reflexive (@eq A) refl) _ _. *)

Definition Asymmetric {A:Type} (R: Relation A A) := Assymetric_Relation.pred A R.

Definition Antisymmetric {A:Type} (R: Relation A A) := Antisymmetric_Relation.pred A R.

(* Goal ∏ {A:Type} (R: @Relation A A), (Asymmetric R) → (Irreflexive R). *)
(*   intros A R. cbv delta beta. *)
(*   intro asym. intro x. assert (contradiction: R x x → ¬ (R x x)). *)
(*   exact (asym x x). *)
(*   intro Rxx. apply contradiction. exact Rxx. exact Rxx. *)
(* Qed. *)

(****************)
(* Transitivity *)
(****************)

Definition Dense {A:Type} (R: Relation A A) := Dense_Relation.pred A R.

Definition Antitransitive {A:Type} (R: Relation A A) := AntiTransitive_Relation.pred A R.

(* transitivity of incomparibility *)

(* Goal ∏ {A:Type} (R: @Relation A A) (x z: A), *)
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
