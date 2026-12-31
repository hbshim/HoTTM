From HoTTM.Foundation Require Export Notations.

#[export] Set Default Proof Mode "Ltac2".

#[export] Set Universe Polymorphism.
#[export] Set Polymorphic Inductive Cumulativity.
#[export] Unset Universe Minimization ToSet.

Declare ML Module "HoTTM.predicates".
Declare ML Module "HoTTM.hits".
Declare ML Module "HoTTM.language".

Module Sig.
  (* Each field predicate reduces to B pr1. Neither needs a prior sum or unit. *)
  Structure Sig@{u} (A : Type@{u}) (B : A → Type@{u}) : Type@{u} := pair
    pr1 : A;
    pr2 : B pr1.

  Arguments pair {A B} _ _.

  Definition exists@{u} {A : Type@{u}} (B : A → Type@{u})
    (x : A) (y : B x) : Sig@{u} A B := @pair@{u} A B x y.
  Register exists as trocq.exist.

End Sig.
Export Sig (Sig).
Export Sig (exists).

Module One.
  Inductive One : Type :=
    pt : One.
  Derive Branches One.
End One.
Export One (One).
Bind Scope type_scope with One.

Module Sum.
  Inductive Sum@{u} (A B: Type@{u}): Type@{u} :=
  | inl : A → (Sum A B)
  | inr : B → (Sum A B).

  Arguments inl {A B} _.
  Arguments inr {A B} _.
  Derive Branches Sum.
End Sum.
Export Sum (Sum).

Module List.
  Inductive List@{u} (A : Type@{u}) : Type@{u} :=
  | nil : List A
  | cons : A → List A → List A.

  Arguments nil {A}.
  Arguments cons {A} _ _.
  Derive Branches List.
End List.

Inductive Zero: Type := .
Bind Scope type_scope with Zero.
Derive Branches Zero.

Module Two.
  Inductive Two : Type :=
  | zero : Two
  | one : Two.
  Derive Branches Two.
End Two.
Export Two (Two).
Bind Scope type_scope with Two.

Module Nat.
  Inductive Nat: Type :=
  | zero: Nat
  | succ: Nat → Nat.

  Fixpoint add (n m : Nat) : Nat :=
    match n with zero => m | succ k => succ (add k m) end.

  Inductive Fin : Nat → Type :=
  | first {n:Nat} : Fin (succ n)
  | next {n:Nat} : Fin n → Fin (succ n).

  (* A branch can be described before transport exists. Its condition
     at a specified index and its packer are resolved in Equality. *)
  Derive Branches Deferred Fin.

  Definition fin_empty (i : Fin zero) : Zero :=
    @Fin_rect (λ n _ ↦ Nat_rect (λ _ ↦ Type) Zero (λ _ _ ↦ One) n)
      (λ _ ↦ One.pt) (λ _ _ _ ↦ One.pt) zero i.

  Derive Branches Nat.
End Nat.
Export Nat (Nat).
Export Nat (Fin).

(* A constant family presents the ordinary product. Its named head also
   distinguishes a componentwise map from a map of dependent sums. *)
Definition product@{u} (A B : Type@{u}) : Type@{u} := Sig@{u} A (λ _ ↦ B).

Module BasicTypeNotations.
  Notation "'id' A" := (fun x : A => x)
    (at level 10, A at next level) : function_scope.

  Notation "g '∘' f" := (fun x => g%_function (f%_function x)) : function_scope.

  Notation "'∑' x .. y , B" :=
    (Sig _ (fun x => .. (Sig _ (fun y => B)) .. )): type_scope.

  (* A witness-carrying existential. Print dependent sums with ∑. *)
  Notation "'∃' x .. y , B" :=
    (Sig _ (fun x => .. (Sig _ (fun y => B)) .. )) (only parsing) : type_scope.

  Notation "A '×' B" :=
    (product A B): type_scope.

  Notation "x .1" :=
    (Sig.pr1 x) : core_scope.
  Notation "x .2" :=
    (Sig.pr2 x) : core_scope.

  Notation "A '↔' B" := ((A → B) × (B → A)): type_scope.

  Notation "( x , y , .. , z )" :=
    (Sig.pair .. (Sig.pair x y) .. z) : type_scope.

  Notation "A '+' B" := (Sum A B): type_scope.

  Notation "'0'" := Zero: type_scope.

  Notation "'1'" := (One): type_scope.

  Notation "'2'" := (Two): type_scope.
  Notation "'0_2'" := (Two.zero): type_scope.
  Notation "'1_2'" := (Two.one): type_scope.

  Notation "'ℕ'" := Nat : type_scope.

  Declare Scope nat_scope.
  Delimit Scope nat_scope with nat.
  Bind Scope nat_scope with Nat.
End BasicTypeNotations.
Export BasicTypeNotations.
