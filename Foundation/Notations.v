(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* HoTTM modification notice, 2026-12-09. The notation declarations are
   adapted for HoTTM's types and operations. See docs/licenses/Rocq-LGPL-2.1.txt. *)

From HoTTM.Infra.Tactics Require Export All.

Reserved Notation "'∏'  x .. y , z" (at level 100, x binder, y binder, z at level 200).
Reserved Notation "'λ' x .. y '↦' z" (at level 100, x binder, y binder, z at level 200).
Reserved Notation "'∑'  x .. y , z" (at level 100, x binder, y binder, z at level 200).
Reserved Notation "'∃'  x .. y , z" (at level 100, x binder, y binder, z at level 200).

(** Notations for propositional connectives *)

Reserved Notation "x -> y" (at level 99, right associativity, y at level 200).
Reserved Notation "x → y" (at level 99, right associativity, y at level 200).
Reserved Notation "x <-> y" (at level 95, no associativity).
Reserved Notation "x ↔ y" (at level 95, no associativity).
Reserved Notation "x ∧ y" (at level 80, right associativity).
Reserved Notation "x ∨ y" (at level 85, right associativity).
Reserved Notation "¬ x" (at level 35, right associativity).

(** Notations for equality *)

Reserved Notation "x = y  :>  z" (at level 70, y at next level, no associativity).
Reserved Notation "x = y" (at level 70, no associativity).
Reserved Notation "x = y = z" (at level 70, no associativity, y at next level).

Reserved Notation "x ≠ y  :>  z" (at level 70, y at next level, no associativity).
Reserved Notation "x ≠ y" (at level 70, no associativity).

(** Notations for pointwise equality and equivalence *)

Reserved Notation "x ∼ y" (at level 70, no associativity).
Reserved Notation "x ≃ y" (at level 70, no associativity).

(** Notations for inequality *)

Reserved Notation "x ≦ y" (at level 70, no associativity).
Reserved Notation "x ≤ y" (at level 70, no associativity).
Reserved Notation "x < y" (at level 70, no associativity).
Reserved Notation "x ≥ y" (at level 70, no associativity).
Reserved Notation "x ≧ y" (at level 70, no associativity).
Reserved Notation "x > y" (at level 70, no associativity).

Reserved Notation "x < y < z" (at level 70, y at next level).
Reserved Notation "x < y ≤ z" (at level 70, y at next level).
Reserved Notation "x ≤ y < z" (at level 70, y at next level).
Reserved Notation "x ≤ y ≤ z" (at level 70, y at next level).

(** Binary notations *)

Reserved Notation "x ·₂ y" (at level 50, left associativity).

Reserved Notation "x + y"  (at level 50, left associativity).
Reserved Notation "x - y"  (at level 50, left associativity).
Reserved Notation "x × y"  (at level 40, left associativity).
Reserved Notation "x * y"  (at level 40, left associativity).
Reserved Notation "x ⋆ y"  (at level 50, left associativity).
Reserved Notation "x ∘ y"  (at level 50, left associativity).
Reserved Notation "x · y"  (at level 50, left associativity).
Reserved Notation "x || y" (at level 50, left associativity).

Reserved Notation "x / y" (at level 40, left associativity).
Reserved Notation "x && y" (at level 40, left associativity).

(* Keep nonassociative whiskering distinct from left-associative products at 40. *)
Reserved Notation "x ·ₗ y" (at level 41, no associativity).
Reserved Notation "x ·ᵣ y" (at level 41, no associativity).


(** Unary notations *)

Reserved Notation "- x" (at level 35, right associativity).
Reserved Notation "/ x" (at level 35, right associativity).
Reserved Notation "x ^ y" (at level 30, right associativity).
Reserved Notation "p ⁻¹" (at level 1, left associativity).
(** Notations for pairs *)

(* tokens of the form '/ ' are translated into breaking points.
   well-bracketed pairs of tokens of the form '[ ' and ']' are
   translated into printing boxes; if there is a line break, an
   extra indentation of the number of spaces after the “[” is applied *)
Reserved Notation "( x , y , .. , z )"
  (at level 0, format "( '[' x ,  '/' y ,  '/' .. ,  '/' z ']' )").

(** Notation "{ x }" is reserved and has a special status as component
    of other notations such as "{ A } + { B }" and "A + { B }" (which
    are at the same level as "x + y");
    "{ x }" is at level 0 to factor with "{ x : A | P }" *)

Reserved Notation "{ x }" (at level 0, x at level 99).

(** Notations for sigma-types or subsets *)

#[warning="-closed-notation-not-level-0"]
Reserved Notation "{ A }  +  { B }" (at level 50, left associativity).
#[warning="-postfix-notation-not-level-1"]
Reserved Notation "A  +  { B }" (at level 50, left associativity).

Reserved Notation "{ x | P }" (at level 0, x at level 99).
Reserved Notation "{ x | P & Q }" (at level 0, x at level 99).

Reserved Notation "{ x : A | P }" (at level 0, x at level 99).
Reserved Notation "{ x : A | P & Q }" (at level 0, x at level 99).

Reserved Notation "{ x & P }" (at level 0, x at level 99).
Reserved Notation "{ x & P & Q }" (at level 0, x at level 99).

Reserved Notation "{ x : A & P }" (at level 0, x at level 99).
Reserved Notation "{ x : A & P & Q }" (at level 0, x at level 99).

Reserved Notation "{ ' pat | P }"
  (at level 0, pat strict pattern, format "{ ' pat  |  P }").
Reserved Notation "{ ' pat | P & Q }"
  (at level 0, pat strict pattern, format "{ ' pat  |  P  &  Q }").

Reserved Notation "{ ' pat : A | P }"
  (at level 0, pat strict pattern, format "{ ' pat  :  A  |  P }").
Reserved Notation "{ ' pat : A | P & Q }"
  (at level 0, pat strict pattern, format "{ ' pat  :  A  |  P  &  Q }").

Reserved Notation "{ ' pat & P }"
  (at level 0, pat strict pattern, format "{ ' pat  &  P }").
Reserved Notation "{ ' pat & P & Q }"
  (at level 0, pat strict pattern, format "{ ' pat  &  P  &  Q }").

Reserved Notation "{ ' pat : A & P }"
  (at level 0, pat strict pattern, format "{ ' pat  :  A  &  P }").
Reserved Notation "{ ' pat : A & P & Q }"
  (at level 0, pat strict pattern, format "{ ' pat  :  A  &  P  &  Q }").

(** Support for Gonthier-Ssreflect's "if c is pat then u else v" *)

Declare Scope core_scope.
Delimit Scope core_scope with core.

Module IfNotations.

Notation "'if' c 'is' p 'then' u 'else' v" :=
  (match c with p => u | _ => v end)
  (at level 200, p pattern at level 100) : core_scope.

End IfNotations.

(** Notations for first and second projections *)

Reserved Notation "p .1" (at level 1, left associativity, format "p .1").
Reserved Notation "p .2" (at level 1, left associativity, format "p .2").

(** Scopes *)

Declare Scope function_scope.
Delimit Scope function_scope with function.
Bind Scope function_scope with Funclass.

Notation "'∏' x .. y , z" :=
  (forall x , .. (forall y, z) .. ) : function_scope.

Notation "A '→' B" := (∏ _:A, B)%_function : function_scope.
Notation "A -> B" := (A → B)%_function (only parsing) : function_scope.

Notation "'λ' x .. y '↦' z" :=
  (fun x => .. (fun y => z) ..) : function_scope.

Declare Scope type_scope.
Delimit Scope type_scope with type.
Bind Scope type_scope with Sortclass.

Open Scope core_scope.
Open Scope function_scope.
Open Scope type_scope.
