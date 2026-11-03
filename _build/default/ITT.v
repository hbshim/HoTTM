Require Export Corelib.Init.Ltac.
From Ltac2 Require Export Ltac2.
Set Default Proof Mode "Classic".
(* Set Printing Universes. *)
(* Set Printing Coercions. *)

Set Universe Polymorphism.
(* Local Set Polymorphic Inductive Cumulativity. *)
(* Local Set Typeclasses Strict Resolution. *)
(* Unset Elimination Schemes. *)
(* Global Unset Strict Universe Declaration. *)
Global Unset Universe Minimization ToSet.

(* `\lambda` `\mapsto` *)
(* `\prod` *)
(* Reserved Notation "'∏'  x .. y , P" (at level 300, (* x binder, y binder, *) right associativity). *)
(* Reserved Notation "'∑'  x .. y , P" (at level 300, (* x binder, y binder, *) right associativity). *)

(* `\to` or `\rightarrow` *)
(* Reserved Notation "x → y" . *)
Reserved Notation "x ⇒ y" (at level 98, right associativity, y at level 200).

Reserved Notation "x '≃' y" (at level 70, no associativity).
Reserved Notation "x = y" (at level 70, no associativity).
Reserved Notation "x = y  :>  A" (at level 70, y at next level, no associativity).
Reserved Notation "x '∼' y" (at level 70, no associativity).
(* `\centerdot` *)
Reserved Notation "x · y" (at level 50, left associativity).
(* `\cdot` *)
Reserved Notation "x · y" (at level 50, left associativity).
Reserved Notation "x - y" (at level 50, left associativity).
Reserved Notation "x ⋆ y" (at level 50, left associativity).
Reserved Notation "x ·ₗ y" (at level 49).
Reserved Notation "x ·ᵣ y" (at level 49).
Reserved Notation "x ·₂ y" (at level 49).
Reserved Notation "A '×' B" (at level 40, left associativity).
Reserved Notation "x + y" (at level 50, left associativity).
Reserved Notation "x ∘ y" (at level 50, left associativity).
Reserved Notation "x ∐ y" (at level 50, left associativity).
Reserved Notation "x ^ y" (at level 30, right associativity).

Reserved Notation "'Ω'" (at level 0, no associativity).

Declare Scope type_scope.
Delimit Scope type_scope with type.

(***********)
(* Π-Types *)
(***********)

Notation "'∏' x .. y , B"
  := (forall x , .. (forall y, B) .. )
       (at level 100, x binder, y binder, B at level 200).

Notation "A '→' B" := (∏ _:A, B)
                        (at level 99, right associativity, B at level 200).

Definition id (A : Type) : A → A
  := (fun (x : A) => x).

Definition compose {A B C : Type} (f: A→B) (g: (B→C))
  := (fun (x:A) => g(f(x))).

Notation "g '∘' f" := (compose f g).

(***********)
(* Σ-Types *)
(***********)

Inductive SIGMA (A:Type) (B: A → Type) : Type
  := pair { pr1 : A;
            pr2 : (B pr1)}.

Arguments pair {A B} _ _.

Arguments pr1 {A B} _.
Arguments pr2 {A B} _.
Notation pr₁ := pr1.
Notation pr₂ := pr2.

Notation "'∑' x .. y , B"
  := (SIGMA _ (fun x => .. (SIGMA _ (fun y => B)) .. ))
       (at level 100, x binder, y binder, B at level 200).

Notation "A '×' B" := (SIGMA A (fun (_ : A) => B)).

(* Notation "'(' x ';' y ')'" := (pair _ x y) (at level 0(* , format "( x ;  '/  ' y )" *)). *)

(* Definition pr1 {A:Type} {B: A→Type} (w: ∑ (x:A), B x) : A. *)
(* Proof. elim w. exact (fun x y => x). Defined. *)


(* Definition pr2 {A:Type} {B: A→Type} (w: ∑ (x:A), B x) : (B (pr₁ w)). *)
(* Proof. elim w. exact (fun x y => y). Defined. *)


(* Definition isLogicalEquiv (A B: Type) := ((A → B) × (B → A)). *)

Notation "A '↔' B" := ((A → B) × (B → A))
                        (at level 99, no associativity, B at level 200).

(***********)
(* ∐-Types *)
(***********)

Inductive COPROD (A B : Type) : Type
  := | inl : A → (COPROD A B)
     | inr : B → (COPROD A B).

Arguments inl {A B} _.
Arguments inr {A B} _.

Notation "A '∐' B" := (COPROD A B) (left associativity).
Notation "A '+' B" := (COPROD A B) (left associativity).

(**********)
(* 𝟘-Type *)
(**********)

Inductive ZERO : Type := .

Notation "'𝟘'" := ZERO (at level 0).

(**********)
(* 𝟙-Type *)
(**********)

Inductive ONE : Type :=
  pt : ONE.

Notation "'𝟙'" := ONE.
Notation "'⋆'" := pt.

(**********)
(* 𝟚-Type *)
(**********)

Inductive TWO : Type :=
| zero_2 : TWO
| one_2 : TWO.
Notation "'𝟚'" := TWO.
Notation "'𝟬_𝟚'" := zero_2.
Notation "'𝟭_𝟚'" := one_2.

Inductive NaturalNumber : Type :=
| zero : NaturalNumber
| succ : NaturalNumber → NaturalNumber.

Notation "'ℕ'" := NaturalNumber.
Notation Nat := NaturalNumber (only parsing).
