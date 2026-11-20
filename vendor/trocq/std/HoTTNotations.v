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

Open Scope fibration_scope.
Open Scope path_scope.

(* The prelude selects type_scope. HoTTM also builds with -noinit, where
   there is no default scope. Give both parsers the same equality. *)
Module NativePathNotation.
  Notation "x = y" := (Equality.eq x y).
  Notation "x = y" := (Equality.eq x y) : type_scope.
End NativePathNotation.
Export NativePathNotation.

Notation paths := Equality.eq.
Notation idpath := (Equality.refl _).
Notation idmap := (BasicTypes.id _).
Notation Bool := bool.
Notation Empty := False.
Notation "f == g" := (Homotopy.homotopy f g).
Notation "g 'o' f" := (BasicTypes.Map.compose f g).

Notation "( x ; y )" := (BasicTypes.Sig.pair x y) : fibration_scope.
Notation "x .1" := (BasicTypes.Sig.pr1 x) : fibration_scope.
Notation "x .2" := (BasicTypes.Sig.pr2 x) : fibration_scope.
(* A retract of B consists of g : B -> A and a section f with g (f a) = a. *)
Notation "A <->> B" := (BasicTypes.Sig.Sigma (B -> A) Homotopy.RightInverse) : fibration_scope.

Notation "1" := (Equality.refl _) : path_scope.
Notation "e ^" := (Equality.Eq.inv e%path) : path_scope.
Notation "p @ q" := (Equality.Eq.concat p q) : path_scope.
