Require Export Ltac2.Ltac2 HoTTM.Foundation.Notations.

#[export] Set Default Proof Mode "Ltac2".

#[export] Set Universe Polymorphism.
#[export] Set Polymorphic Inductive Cumulativity.
#[export] Unset Universe Minimization ToSet.

Definition id (A : Type) := (λ(x:A)↦x): A→A.

Module Map.
  Definition compose {A B C : Type} (f: A→B) (g:B→C) :=
    (λ (x:A) ↦ (g (f x))) : A → C.
End Map.


Module Sig.
  Inductive Sigma (A:Type) (B:A→Type) : Type :=
    pair { pr1 : A;
           pr2 : (B pr1)}.

  Arguments pair {A B} _ _.
  Arguments pr1 {A B} _.
  Arguments pr2 {A B} _.

  Definition trocq_exist {A:Type} (B:A→Type) (x:A) (y:B x) : Sigma A B :=
    @Sig.pair A B x y.
  Register trocq_exist as trocq.exist.
End Sig.

Module Sum.
  Inductive Coprod (A B : Type): Type :=
  | inl : A → (Coprod A B)
  | inr : B → (Coprod A B).

  Arguments inl {A B} _.
  Arguments inr {A B} _.
End Sum.

Inductive Zero: Type := .

Module One.
  Inductive One : Type :=
    pt : One.
End One.

Module Two.
  Inductive Two : Type :=
  | zero : Two
  | one : Two.
End Two.

Module Nat.
  Inductive NaturalNumber: Type :=
  | zero: NaturalNumber
  | succ: NaturalNumber → NaturalNumber.

  Inductive Fin : NaturalNumber → Type :=
  | first {n:NaturalNumber} : Fin (succ n)
  | next {n:NaturalNumber} : Fin n → Fin (succ n).

End Nat.

Module BasicTypeNotations.
  Notation "g '∘' f" := (Map.compose f g)%_function.

  Notation "'∑' x .. y , B" :=
    (Sig.Sigma _ (λ x ↦ .. (Sig.Sigma _ (λ y ↦ B)) .. )): type_scope.

  Notation "A '×' B" :=
    (Sig.Sigma A (λ (_:A) ↦ B)): type_scope.

  Notation pr₁ := Sig.pr1.
  Notation pr₂ := Sig.pr2.
  Notation "x .1" :=
    (Sig.pr1 x) (at level 1, left associativity, format "x .1").
  Notation "x .2" :=
    (Sig.pr2 x) (at level 1, left associativity, format "x .2").

  Notation "A '↔' B" := ((A → B) × (B → A)): type_scope.

  Notation "( x , y , .. , z )" :=
    (Sig.pair .. (Sig.pair x y) .. z) : type_scope.

  Notation "A '+' B" := (Sum.Coprod A B): type_scope.

  Notation inₗ := (Sum.inl).
  Notation inᵣ := (Sum.inr).

  Notation "'𝟘'" := Zero: type_scope.

  Notation "'𝟙'" := (One.One): type_scope.
  Notation "'⋆'" := (One.pt): type_scope.

  Notation "'𝟚'" := (Two.Two): type_scope.
  Notation "'𝟬'" := (Two.zero): type_scope.
  Notation "'𝟭'" := (Two.one): type_scope.

  Notation "'ℕ'" := Nat.NaturalNumber.

  Declare Scope nat_scope.
  Delimit Scope nat_scope with nat.
  Bind Scope nat_scope with Nat.NaturalNumber.
End BasicTypeNotations.
Export BasicTypeNotations.
