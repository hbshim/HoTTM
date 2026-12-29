From HoTTM.Foundation Require Equivalence.

Reserved Notation "p ^" (at level 1, format "p '^'").
Reserved Notation "p @ q" (at level 20).
Reserved Notation "f == g" (at level 70, no associativity).
Reserved Notation "g 'o' f" (at level 40, left associativity).
Reserved Notation "x .1" (at level 1, left associativity, format "x '.1'").
Reserved Notation "x .2" (at level 1, left associativity, format "x '.2'").
Reserved Notation "A <=> B" (at level 70, no associativity, format "A  <=>  B").
Reserved Notation "A <->> B" (at level 70).

Declare Scope fibration_scope.
Declare Scope path_scope.
Delimit Scope path_scope with path.

(* The shared notation prefix opens type_scope, function_scope and
   core_scope. Path algebra and pair syntax stay local to their clients. *)
Module NativePathNotation.
  Open Scope function_scope.
  Open Scope type_scope.
  Notation "x = y" := (Equality.eq x y) : type_scope.
End NativePathNotation.
Export NativePathNotation.

Notation paths := Equality.eq.
Notation idpath := (Equality.refl _).
Notation idmap := (fun x => x).
Notation Bool := BasicTypes.Two.Two.
Notation Empty := BasicTypes.Zero.
Notation "f == g" := (Homotopy.homotopy f g) : type_scope.
Notation "g 'o' f" := (fun x => g (f x)) : function_scope.

Notation "( x ; y )" := (BasicTypes.Sig.pair x y) : fibration_scope.
Notation "x .1" := (BasicTypes.Sig.pr1 x) : fibration_scope.
Notation "x .2" := (BasicTypes.Sig.pr2 x) : fibration_scope.
(* A retract of B consists of g : B -> A and a section f with g (f a) = a. *)
Notation "A <->> B" := (BasicTypes.Sig.Sig (B -> A) Homotopy.RightInverse.RightInverse) : fibration_scope.

Notation "e ^" := (Equality.Eq.inv e%path) : path_scope.
Notation "p @ q" := (Equality.Eq.concat p q) : path_scope.
