From Corelib.Init Require Logic.
From Trocq Require Import Trocq.
Require Import HoTTM.Foundation.Equivalence HoTTM.Infra.Trocq.Bridge.

Fail Trocq Register Funext rocq_path_forall rocq_path_forall_eta.

Section Coverage.
  Universe i j k.
  Constraint i < j, j < k.

  Context (A A' : Type@{i}) (B B' : Type@{j}).
  Context (RA : Param44.Rel@{i} A A') (RB : Param44.Rel@{j} B B').
  Context (F : A → Type@{j}) (F' : A' → Type@{j}).
  Context (RF : ∏ (x : A) (x' : A'), RA x x' → Param44.Rel@{j} (F x) (F' x')).
  Trocq Use RA RB RF.

  Section Check_arrow_2b0.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param2b0.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_2b0 X Y (R : Param2b0.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_2b0.

    Definition transfer_arrow_2b0 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_2b0.

  Section Check_arrow_30.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param30.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_30 X Y (R : Param30.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_30.

    Definition transfer_arrow_30 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_30.

  Section Check_arrow_40.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param40.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_40 X Y (R : Param40.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_40.

    Definition transfer_arrow_40 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_40.

  Section Check_arrow_02b.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param02b.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_02b X Y (R : Param02b.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_02b.

    Definition transfer_arrow_02b (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_02b.

  Section Check_arrow_03.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param03.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_03 X Y (R : Param03.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_03.

    Definition transfer_arrow_03 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_03.

  Section Check_arrow_04.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param04.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_04 X Y (R : Param04.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_04.

    Definition transfer_arrow_04 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_04.

  Section Check_arrow_2b3.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param2b3.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_arrow_2b3 X Y (R : Param2b3.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_arrow_2b3.

    Definition transfer_arrow_2b3 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_2b3.

  Section Check_arrow_44.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param44.Rel@{k} X Y),
      (∏ (x : X) (y : Y) (r : R x y),
        Logic.eq (map_in_R R x y (R_in_map R x y r)) r) →
      (∏ (x : X) (y : Y) (r : R x y),
        Logic.eq (comap_in_R R y x (R_in_comap R y x r)) r) →
      P' Y → P X).

    Local Definition observe_arrow_44 X Y (R : Param44.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R (R_in_mapK R) (λ x y r ↦ R_in_comapK R y x r)).
    Trocq Use observe_arrow_44.

    Definition transfer_arrow_44 (target : P' (A' → B')) : P (A → B).
    Proof.
      ltac1:(trocq to (P' (A' -> B'))).
      exact target.
    Defined.
  End Check_arrow_44.

  Section Check_forall_2b0.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param2b0.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_2b0 X Y (R : Param2b0.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_2b0.

    Definition transfer_forall_2b0 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_2b0.

  Section Check_forall_30.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param30.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_30 X Y (R : Param30.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_30.

    Definition transfer_forall_30 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_30.

  Section Check_forall_40.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param40.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_40 X Y (R : Param40.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_40.

    Definition transfer_forall_40 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_40.

  Section Check_forall_02b.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param02b.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_02b X Y (R : Param02b.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_02b.

    Definition transfer_forall_02b (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_02b.

  Section Check_forall_03.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param03.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_03 X Y (R : Param03.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_03.

    Definition transfer_forall_03 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_03.

  Section Check_forall_04.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param04.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_04 X Y (R : Param04.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_04.

    Definition transfer_forall_04 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_04.

  Section Check_forall_2b3.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param2b3.Rel@{k} X Y),
      P' Y → P X).

    Local Definition observe_forall_2b3 X Y (R : Param2b3.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R).
    Trocq Use observe_forall_2b3.

    Definition transfer_forall_2b3 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_2b3.

  Section Check_forall_44.
    Context (P P' : Type@{k} → Type).
    Context (consume : ∏ (X Y : Type@{k}) (R : Param44.Rel@{k} X Y),
      (∏ (x : X) (y : Y) (r : R x y),
        Logic.eq (map_in_R R x y (R_in_map R x y r)) r) →
      (∏ (x : X) (y : Y) (r : R x y),
        Logic.eq (comap_in_R R y x (R_in_comap R y x r)) r) →
      P' Y → P X).

    Local Definition observe_forall_44 X Y (R : Param44.Rel@{k} X Y) :
      Param01.Rel (P X) (P' Y) := mkParam01 (consume X Y R (R_in_mapK R) (λ x y r ↦ R_in_comapK R y x r)).
    Trocq Use observe_forall_44.

    Definition transfer_forall_44 (target : P' (∏ x : A', F' x)) : P (∏ x : A, F x).
    Proof.
      ltac1:(trocq to (P' (forall x : A', F' x))).
      exact target.
    Defined.
  End Check_forall_44.

End Coverage.

Print Assumptions transfer_arrow_2b0.
Print Assumptions transfer_arrow_30.
Print Assumptions transfer_arrow_40.
Print Assumptions transfer_arrow_02b.
Print Assumptions transfer_arrow_03.
Print Assumptions transfer_arrow_04.
Print Assumptions transfer_arrow_2b3.
Print Assumptions transfer_arrow_44.
Print Assumptions transfer_forall_2b0.
Print Assumptions transfer_forall_30.
Print Assumptions transfer_forall_40.
Print Assumptions transfer_forall_02b.
Print Assumptions transfer_forall_03.
Print Assumptions transfer_forall_04.
Print Assumptions transfer_forall_2b3.
Print Assumptions transfer_forall_44.

Set Printing Universes.
About transfer_arrow_44.
About transfer_forall_44.
Unset Printing Universes.
