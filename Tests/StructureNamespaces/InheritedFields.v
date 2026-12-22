From HoTTM.Foundation Require Import Categories.

(* The law depends on both operations. Its proof remains a stored field. *)
Prod Inductive Monoid := {
  Obj :> Type;
  mul : Obj → Obj → Obj;
  unit : Obj;
  assoc : ∏ x y z : Obj, mul (mul x y) z = mul x (mul y z);
  left_unit : ∏ x : Obj, mul unit x = x;
  right_unit : ∏ x : Obj, mul x unit = x
}.

Prod Inductive Additive := {
  monoid {| Obj; add ::= mul; zero ::= unit; assoc; left_unit; right_unit |} :> Monoid;
  comm : ∏ x y : Obj, add x y = add y x
}.

(* Inventory order is irrelevant. Local aliases coexist with the original
   operations, shadow outer abbreviations, and admit ordinary inner binders. *)
Module Aliases.
  Local Notation plus := Monoid.mul.
  Prod Inductive LocalNames := {
    monoid {| left_unit; plus := mul; Obj; assoc; origin := unit; right_unit; |} :> Monoid;
    fixes : ∏ x : Obj, plus origin x = mul unit x;
    shadow (plus : Obj) : plus = plus
  }.
  Fail Check LocalNames.plus.
  Fail Check LocalNames.plus_pred.
  Fail Check LocalNames.origin.
  Example restored (M : Monoid) : plus M = Monoid.mul M := refl _.
  Example computes (M : LocalNames) : LocalNames.mul M = Monoid.mul M := refl _.
  Example original_law (M : LocalNames) : LocalNames.left_unit M = Monoid.left_unit M := refl _.
End Aliases.

Fail Check Additive.mul.
Fail Check Additive.unit.
Fail Check Additive.mul_pred.
Fail Check Additive.comm_pred.
Check Additive.add_pred.
Check Additive.zero_pred.
Check Additive.right_unit_pred.
Check Additive.pred.
Derive Completions Additive.
Check add_completion.
Fail Check mul_completion.

Example comm_condition (A : Type) (op : A → A → A) :
  Additive.add_pred A op =
    (∑ (e : A) (_ : ∏ x y z : A, op (op x y) z = op x (op y z))
       (_ : ∏ x : A, op e x = x) (_ : ∏ x : A, op x e = x),
       ∏ x y : A, op x y = op y x) := refl _.

Section OpenInputs.
  Context (M : Monoid) (h : ∏ x y : M, Monoid.mul M x y = Monoid.mul M y x).
  Definition abelian : Additive := Additive.literal {|
    Obj := Monoid.Obj M; add := Monoid.mul M; zero := Monoid.unit M;
    assoc := Monoid.assoc M; left_unit := Monoid.left_unit M;
    right_unit := Monoid.right_unit M; comm := h
  |}.
  Example build : Additive.monoid abelian =
    Monoid.Build_Monoid (Monoid.Obj M) (Monoid.mul M) (Monoid.unit M)
      (Monoid.assoc M) (Monoid.left_unit M) (Monoid.right_unit M) := refl _.
  Example explicit : @Additive.literal {|
    Obj := Monoid.Obj M; add := Monoid.mul M; zero := Monoid.unit M;
    assoc := Monoid.assoc M; left_unit := Monoid.left_unit M;
    right_unit := Monoid.right_unit M; comm := h; |} = abelian := refl _.
  Fail Check Additive.literal {| Obj := Monoid.Obj M; mul := Monoid.mul M |}.
  Context (N : Additive).
  Example forget : Monoid.mul N = Additive.add N := refl _.
  Example law : Monoid.assoc N = Additive.assoc N := refl _.
End OpenInputs.

Module Indices.
  Prod Inductive Family (A : Type) := {
    choose {i : A} (x : A) : A;
    act [X : Type] (x : X) : X
  }.
  Arguments Family.choose {A} _ {index} _ : rename.
  Prod Inductive Child (A : Type) := {
    family {| pick := choose; apply_at ::= act |} :> Family A;
    fixes : ∏ x : A, pick (index:=x) x = apply_at x;
    explicit : ∏ x : A, @pick x x = Family.choose family (index:=x) x
  }.
  Example partial (A : Type) (c : Child A) : Child.apply_at c = @Family.act A c := refl _.
  Example named (A : Type) (c : Child A) (x : A) :
    Child.choose c (index:=x) x = @Family.choose A c x x := refl _.
  Fail Check Child.pick.
End Indices.

Module Diagrams.
  Declare Scope diagram_scope.
  Delimit Scope diagram_scope with diag.
  Prod Inductive Pointed := {
    category {| Obj; Arrow ::= Hom; identity; then_compose := compose;
                left_unit; right_unit; assoc |} :> Category
      where "g '∘' f" := (then_compose g f) : diagram_scope;
    base : Obj;
    loop : Arrow base base;
    square : (loop ∘ loop)%diag = Category.compose category loop loop
  }.
  Example comp (D : Pointed) : @Pointed.compose D = @Category.compose D := refl _.
  Fail Check Pointed.then_compose.
  Fail Check Pointed.Hom.
  Fail Check then_compose.
  Fail Check (λ (D : Pointed) ↦ (Pointed.loop D ∘ Pointed.loop D)%diag).
End Diagrams.

Fail Prod Inductive Missing := { q {| Obj |} :> Quiver }.
Fail Prod Inductive Empty := { q {| |} :> Quiver }.
Fail Prod Inductive Unknown := { q {| Obj; Hom; edge |} :> Quiver }.
Fail Prod Inductive Repeated := { q {| Obj; Hom; edges ::= Hom |} :> Quiver }.
Fail Prod Inductive Clash := { q {| Obj; Obj ::= Hom |} :> Quiver }.
Fail Prod Inductive LocalClash := { q {| Obj; Arrow := Hom |} :> Quiver; Arrow : Type }.
Fail Prod Inductive ParentClash := { q {| q ::= Obj; Hom |} :> Quiver }.
Fail Prod Inductive ParameterClash (X : Type) := { q {| X ::= Obj; Hom |} :> Quiver }.
Fail Prod Inductive WrongKind := { q {| Obj |} :> Type }.
Fail Prod Inductive BadLaw := { q {| Obj; arrow := Hom |} :> Quiver; law : arrow }.
Fail Check BadLaw.arrow.
Prod Inductive BadLaw := { q {| Obj; arrow := Hom |} :> Quiver; law : ∏ x : Obj, arrow x x }.
Fail Check BadLaw.arrow.
Fail Print Structure One.

Module BinderScope.
  Module Constants.
    Definition Carrier := One.
  End Constants.
  Import Constants.
  Prod Inductive Family (A : Type) := { B : Type; value : A }.
  (* Replaying the parent under B must not silently change its argument. *)
  Fail Prod Inductive Capture := { p {| Carrier := B; value |} :> Family Carrier }.
  Fail Prod Inductive Capture := { p {| Carrier ::= B; value |} :> Family (@Carrier) }.
  Prod Inductive Qualified := { p {| Carrier := B; value |} :> Family Constants.Carrier }.
  Example parameter (c : Qualified) : Family Carrier := Qualified.p c.
  Prod Inductive Bound := { p {| Carrier ::= B; value |} :> Family (∏ Carrier : Type, Carrier) }.

  Prod Inductive Operations := {
    lift (A : Type) {B : A → Type} (a : A) (b : B a) : B a;
    choose [T : Type] (x : T) : T
  }.
  Prod Inductive Laws := {
    parent {| act := lift; select_value := choose |} :> Operations;
    coherent : ∏ (X : Type) (Y : X → Type) (u : X) (v : Y u),
      act X (B:=Y) u v = select_value v;
    partial : select_value = @choose
  }.

  (* Local aliases must not impose an extra universe on the carrier. *)
  Prod Inductive Indexed := { q {| T := Obj; edges ::= Hom |} :> Quiver; f : T → T }.
  Section Levels.
    Universes i j. Constraint j < i.
    Example independent (C : Indexed@{i j}) : QuiverH@{i j} := C.
  End Levels.
End BinderScope.

Module OrdinarySyntax.
  Definition Structure := Type.
  Print Structure.
  Local Notation "x '::=' y" := (x = y) (at level 80).
  Prod Inductive LocalOp := {
    q {| T ::= Obj; edges ::= Hom |} :> Quiver;
    f : T → T;
    law : ∏ x : T, f x ::= x
  }.
  Example unaffected (X : Type) : X ::= X := refl _.
End OrdinarySyntax.

(* Both parents have a multiplication. Only the carrier is common. *)
Prod Inductive AbelianGroup := {
  Obj :> Type;
  mul : Obj → Obj → Obj;
  unit : Obj;
  inv : Obj → Obj;
  assoc : ∏ x y z, mul (mul x y) z = mul x (mul y z);
  left_unit : ∏ x, mul unit x = x;
  right_unit : ∏ x, mul x unit = x;
  left_inv : ∏ x, mul (inv x) x = unit;
  right_inv : ∏ x, mul x (inv x) = unit;
  comm : ∏ x y, mul x y = mul y x
}.

Fail Prod Inductive RingLike := {
  additive {| Obj; add ::= mul; zero ::= unit; neg ::= inv; assoc;
              zero_add ::= left_unit; add_zero ::= right_unit;
              neg_add ::= left_inv; add_neg ::= right_inv; add_comm ::= comm |} :> AbelianGroup;
  multiplicative {| Obj; mul; unit; assoc; left_unit; right_unit |} :> Monoid
}.
Fail Check RingLike.Obj.

Prod Inductive RingLike := {
  additive {| Obj; add ::= mul; zero ::= unit; neg ::= inv; add_assoc ::= assoc;
              zero_add ::= left_unit; add_zero ::= right_unit;
              neg_add ::= left_inv; add_neg ::= right_inv; add_comm ::= comm |} :> AbelianGroup;
  multiplicative {| Obj; mul; unit; assoc; left_unit; right_unit |} :> Monoid;
  distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z)
}.

Example additive_parent (R : RingLike) : RingLike.additive R =
  AbelianGroup.Build_AbelianGroup (RingLike.Obj R) (RingLike.add R) (RingLike.zero R)
    (RingLike.neg R) (RingLike.add_assoc R) (RingLike.zero_add R) (RingLike.add_zero R)
    (RingLike.neg_add R) (RingLike.add_neg R) (RingLike.add_comm R) := refl _.
Example multiplicative_parent (R : RingLike) : RingLike.multiplicative R =
  Monoid.Build_Monoid (RingLike.Obj R) (RingLike.mul R) (RingLike.unit R)
    (RingLike.assoc R) (RingLike.left_unit R) (RingLike.right_unit R) := refl _.
Example one_carrier (R : RingLike) : AbelianGroup.Obj R = Monoid.Obj R := refl _.

(* No sethood hypothesis. The second point's type is convertible to the
   first, and the carrier coercion comes from the second parent. *)
Definition underlying (A : Type) := A.
Prod Inductive Left := {
  base : Type; point : base; law : point = point; left : law = law
}.
Prod Inductive Right := {
  base :> Type; point : underlying base; law : point = point; right : law = law
}.
Prod Inductive Shared := {
  l {| base; point; law; left |} :> Left;
  r {| base; point; witness := law; right |} :> Right;
  agrees : left = right;
  fixed : witness = law
}.
Fail Check Shared.witness.
Example shared_law (s : Shared) : Left.law s = Right.law s := refl _.
Example shared_point (s : Shared) : s := Shared.point s.
Example shared_obligations (A : Type) (x : A) (p : x = x) :
  Shared.law_pred A x p =
    (∑ (u v : p = p) (_ : u = v), p = p) := refl _.
Derive Completions Shared.
Example shared_completion (A : Type) (x : A) (p : x = x) :
  law_completion A x p = Shared.law_pred A x p := refl _.

Prod Inductive Separate := {
  l {| base; point; law; left |} :> Left;
  r {| base; point; other ::= law; right |} :> Right
}.
Section Witnesses.
  Context (A : Type) (x : A) (p q : x = x).
  Definition together : Shared := Shared.literal {|
    base := A; point := x; law := p; left := refl p; right := refl p;
    agrees := refl (refl p); fixed := refl p
  |}.
  Example one_slot : together = Shared.Build_Shared A x p (refl p) (refl p)
    (refl (refl p)) (refl p) := refl _.
  Fail Check Shared.literal {| base := A; point := x; law := p; law := q |}.
  Definition apart : Separate := @Separate.literal {|
    base := A; point := x; law := p; left := refl p; other := q; right := refl q
  |}.
  Example first_law : Left.law apart = p := refl _.
  Example second_law : Right.law apart = q := refl _.
  Fail Definition independent : Left.law apart = Right.law apart := refl _.
End Witnesses.
Print Assumptions shared_law.
Print Assumptions second_law.

Module SharingChecks.
  Fail Prod Inductive Plain := { l :> Left; r :> Right }.
  Fail Prod Inductive Mixed := { l :> Left; r {| base; point; law; right |} :> Right }.
  Fail Prod Inductive Mixed := { l {| base; point; law; left |} :> Left; r :> Right }.
  Fail Prod Inductive LocalFirst := { base : Type; l {| base; point; law; left |} :> Left }.
  Fail Prod Inductive LocalLast := { l {| base; point; law; left |} :> Left; base : Type }.
  Fail Prod Inductive SameList := {
    l {| base; point; law; left |} :> Left;
    r {| base; point; law; law ::= right |} :> Right
  }.
  Fail Prod Inductive DifferentPoints := {
    l {| base; point; law; left |} :> Left;
    r {| base; another ::= point; law; right |} :> Right
  }.
  Prod Inductive First := { a : Type }.
  Prod Inductive Second := { b : Type }.
  Fail Prod Inductive AliasCapture := { p {| a |} :> First; q {| a := b |} :> Second }.
  Fail Prod Inductive AliasCapture := { p {| b := a |} :> First; q {| b |} :> Second }.
  Fail Prod Inductive AliasCapture := { p {| t := a |} :> First; q {| t := b |} :> Second }.
  Prod Inductive Independent := { p {| t := a |} :> First; q {| u := b |} :> Second }.
  Example two_types (A B : Type) : Independent.b (Independent.Build_Independent A B) = B := refl _.
  (* A cumulative inclusion alone cannot justify sharing in either order. *)
  Fail Prod Inductive Levels@{i j + | i < j} := {
    p {| a |} :> First@{i}; q {| a ::= b |} :> Second@{j}
  }.
  Fail Prod Inductive Levels@{i j + | i < j} := {
    p {| a |} :> First@{j}; q {| a ::= b |} :> Second@{i}
  }.

  Prod Inductive TwoTypes := { b : Type; c : Type }.
  Fail Prod Inductive InOneParent := {
    p {| a |} :> First; q {| a ::= b; a ::= c |} :> TwoTypes
  }.
  Prod Inductive Three := {
    p {| a |} :> First; q {| a ::= b |} :> Second; r {| a ::= b; c |} :> TwoTypes
  }.
  Example all_three (s : Three) : First.a s = TwoTypes.b s := refl _.
  Example second_and_third (s : Three) : Second.b s = TwoTypes.b s := refl _.
  Prod Inductive Choice := { a : One }.
  Prod Inductive Pointed := { a :> Type; point : a }.
  (* The second parent's dependent field already needs a to be a type. *)
  Fail Prod Inductive BadDependency := {
    p {| a |} :> Choice; q {| a; point |} :> Pointed
  }.
  (* A coercion of the argument would typecheck, but would change it. *)
  Prod Inductive Holds := { a : Pointed }.
  Fail Prod Inductive NoCoercion := { p {| a |} :> Holds; q {| a |} :> First }.

  Prod Inductive Indexed {A : Type} (x : A) := { value : A; fixed : x = value }.
  Prod Inductive Element (A : Type) := { value : A }.
  Prod Inductive Chosen (A : Type) (x : A) := {
    e {| value |} :> Element A; i {| value; fixed |} :> Indexed x
  }.
  Example inferred (A : Type) (x : A) (s : Chosen A x) :
    Element.value s = Indexed.value s := refl _.

  Prod Inductive Action := { apply_at {T : Type} (x : T) : T }.
  Prod Inductive Map := { act {T : Type} (y : T) : T }.
  Prod Inductive Partial := { act [T : Type] (y : T) : T }.
  Prod Inductive Explicit := { act (T : Type) (y : T) : T }.
  Prod Inductive Renamed := { act {U : Type} (y : U) : U }.
  Fail Prod Inductive Bad := { a {| apply_at |} :> Action; m {| apply_at ::= act |} :> Partial }.
  Fail Prod Inductive Bad := { a {| apply_at |} :> Action; m {| apply_at ::= act |} :> Explicit }.
  Fail Prod Inductive Bad := { a {| apply_at |} :> Action; m {| apply_at ::= act |} :> Renamed }.
  Prod Inductive Actions := {
    a {| f := apply_at |} :> Action;
    m {| apply_at ::= act |} :> Map;
    fixes : ∏ (A : Type) (x : A), f (T:=A) x = apply_at x
  }.
  Example named (s : Actions) (A : Type) (x : A) :
    Actions.apply_at s (T:=A) x = Map.act s x := refl _.
  Example partial (s : Actions) : @Action.apply_at s = @Map.act s := refl _.
End SharingChecks.

Fail Check RingLikeStructure.
Fail Check SharedStructure.
Check AdditiveStructure.comm.
Check Aliases.LocalNamesStructure.fixes.
Fail Check Aliases.LocalNamesStructure.plus.
Check Indices.ChildStructure.explicit.
Example fixed_comm (M : Monoid) (h : ∏ x y : M, Monoid.mul M x y = Monoid.mul M y x) :
  AdditiveStructure.comm (@AdditiveStructure.literal M {| comm := h |}) = h := refl _.
