(* Exercise both manual and automatic binary registration, then inspect the
   generated strong rules after importing them from compiled libraries. *)
From Trocq Require Import Trocq Relnm.
(* Stock Rocq inputs explicitly exercise interoperability. The binary relations
   below are adapted from Trocq (LGPL-3.0, see ../../LICENSE). *)
Set Universe Polymorphism.
Unset Universe Minimization ToSet.
Import Corelib.Init.Datatypes (prod(..), sum(..), list(..), option(..), nat(..), bool(..)).

Inductive prod_R (A1 A2 : Type) (A_R : A1 -> A2 -> Type) (B1 B2 : Type) (B_R : B1 -> B2 -> Type)
: prod A1 B1 -> prod A2 B2 -> Type :=
  pair_R : forall (a1 : A1) (a2 : A2),
A_R a1 a2 -> forall (b3 : B1) (b4 : B2),
B_R b3 b4 -> prod_R A1 A2 A_R B1 B2 B_R (@pair A1 B1 a1 b3) (@pair A2 B2 a2 b4).

Elpi derive.param2.register "Corelib.Init.Datatypes.prod" "prod_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.pair" "pair_R".
#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.prod.

Inductive sum_R (A A' : Type) (R : A -> A' -> Type) (B B' : Type) (S : B -> B' -> Type)
    : sum A B -> sum A' B' -> Type :=
| inl_R x x' (r : R x x') : sum_R A A' R B B' S (inl x) (inl x')
| inr_R y y' (s : S y y') : sum_R A A' R B B' S (inr y) (inr y').

Elpi derive.param2.register "Corelib.Init.Datatypes.sum" "sum_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.inl" "inl_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.inr" "inr_R".
#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.sum.

Inductive list_R (A A' : Type) (R : A -> A' -> Type) : list A -> list A' -> Type :=
| nil_R : list_R A A' R nil nil
| cons_R x x' (rx : R x x') xs xs' (rs : list_R A A' R xs xs') :
    list_R A A' R (cons x xs) (cons x' xs').

Elpi derive.param2.register "Corelib.Init.Datatypes.list" "list_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.nil" "nil_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.cons" "cons_R".
#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.list.

Inductive option_R (A A' : Type) (R : A -> A' -> Type) : option A -> option A' -> Type :=
| Some_R x x' (r : R x x') : option_R A A' R (Some x) (Some x')
| None_R : option_R A A' R None None.

Elpi derive.param2.register "Corelib.Init.Datatypes.option" "option_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.None" "None_R".
Elpi derive.param2.register "Corelib.Init.Datatypes.Some" "Some_R".
#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.option.

#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.nat.
#[prefix="Bool_", only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.bool.
Inductive EmptyR : Corelib.Init.Logic.False -> Corelib.Init.Logic.False -> Type := .
Elpi derive.param2.register "Corelib.Init.Logic.False" "EmptyR".
#[prefix="Empty_", only(trocq_poly)] Elpi derive Corelib.Init.Logic.False.
From HoTTM.Foundation Require Import Equality.

Set Universe Polymorphism.
Inductive Box@{u} (A : Type@{u}) : Type@{u} := box (x : A).
#[only(trocq_poly)] Elpi derive Box.

Inductive Tree@{u} (A : Type@{u}) : Type@{u} :=
| leaf (x : A)
| branch (l r : Tree A).
#[only(trocq_poly)] Elpi derive Tree.

(* A second request must find the polymorphic result in the registry. *)
#[only(trocq_poly)] Elpi derive Tree.

(* No binary relation or constructors are supplied for this recursive template. *)
Section TemplateInput.
  Local Unset Universe Polymorphism.
  #[universes(template)] Inductive RawTemplate (A : Type) :=
  | raw_nil | raw (x : A) (xs : RawTemplate A).
  #[universes(template)] Inductive TemplatePair (A B : Type) := template_pair (x : A) (y : B).
End TemplateInput.
#[only(trocq_poly)] Elpi derive RawTemplate.
#[only(trocq_poly)] Elpi derive TemplatePair.

Section TwoTemplateParameters.
  Universe i j k. Constraint i < j, j < k.
  Context (A : Type@{i}) (B : Type@{j}).
  Definition binary_at_two_levels := TemplatePair_R@{i j k} A A (@Equality.eq A) B B (@Equality.eq B).
  Definition strong_at_two_levels := TemplatePair_rel44 A A (id_Param44 A) B B (id_Param44 B).
End TwoTemplateParameters.

(* A template may also have an explicitly fixed argument. Do not erase it. *)
Monomorphic Universe rigid_carrier.
Section MixedInput.
  Local Unset Universe Polymorphism.
  #[universes(template)] Inductive Mixed (A : Type) (B : Type@{rigid_carrier}) :=
    mixed (x : A) (y : B).
End MixedInput.
Fail #[only(trocq_poly)] Elpi derive Mixed.
Fail Check Mixed_R.
Section MixedBounds.
  Universe i. Constraint Mixed.u0 < i, rigid_carrier < i.
  Definition mixed_high_first (A : Type@{i}) (B : Type@{rigid_carrier}) := Mixed A B.
  Fail Definition mixed_high_second (A B : Type@{i}) := Mixed A B.
End MixedBounds.

(* Direct stock translation of a separate source, without the template adapter. *)
Section StockInput.
  Local Unset Universe Polymorphism.
  #[universes(template)] Inductive StockTemplate (A : Type) := stock (x : A).
End StockInput.
Elpi Query derive lp:{{ coq.locate "StockTemplate" (indt I),
  @univpoly! ==> @keepunivs! ==> derive.param2.main (indt I) "" _ }}.

Elpi Command check_inductive_rules.
Elpi Accumulate Db trocq.db.
Elpi Accumulate Db derive.param2.db.
Elpi Accumulate lp:{{
  pred check-classes i:gref, i:string.
  check-classes Ind Name :-
    coq.env.global Ind I,
    std.forall [map0,map1,map2a,map2b,map3,map4] (m\
      std.forall [map0,map1,map2a,map2b,map3,map4] (n\ sigma Id Expected R\
        Id is Name ^ "_rel" ^ {map-class.to_string m} ^ {map-class.to_string n},
        coq.locate Id Expected, trocq.db.param-ind I (pc m n) R,
        R = pglobal Expected _, coq.typecheck R _ ok)).
  main [str Name, str Prefix] :- coq.locate Name Ind, check-classes Ind Prefix.
  main [str Name, str Binary, str K, str KR, str Prefix] :- std.do! [
    coq.locate Name Ind, coq.locate Binary Rel, coq.locate K Ctor, coq.locate KR RelCtor,
    std.forall [pr Ind Rel, pr Ctor RelCtor] (p\ sigma S T X Y Z\ p = pr S T,
      coq.env.global S X, param X X Y, paramR X X Z,
      Y = pglobal T _, Z = pglobal T _, coq.typecheck Y _ ok, coq.typecheck Z _ ok),
    check-classes Ind Prefix
  ].
}}.
(* This registry contains Rocq's stock option. The native option has its own rule. *)
Import Corelib.Init.Datatypes (option(..)).
Elpi check_inductive_rules "nat" "nat".
Elpi check_inductive_rules "bool" "Bool".
Elpi check_inductive_rules "False" "Empty".
Elpi check_inductive_rules "Corelib.Init.Datatypes.prod" "prod_R" "Corelib.Init.Datatypes.pair" "pair_R" "prod".
Elpi check_inductive_rules "Corelib.Init.Datatypes.list" "list_R" "Corelib.Init.Datatypes.cons" "cons_R" "list".
Elpi check_inductive_rules "Corelib.Init.Datatypes.sum" "sum_R" "Corelib.Init.Datatypes.inl" "inl_R" "sum".
Elpi check_inductive_rules "Corelib.Init.Datatypes.option" "option_R" "Corelib.Init.Datatypes.Some" "Some_R" "option".
Elpi check_inductive_rules "Corelib.Init.Datatypes.option" "option_R" "Corelib.Init.Datatypes.None" "None_R" "option".
Elpi check_inductive_rules "Box" "Box_R" "box" "box_R" "Box".
Elpi check_inductive_rules "Tree" "Tree_R" "branch" "branch_R" "Tree".

Elpi check_inductive_rules "RawTemplate" "RawTemplate_R" "raw" "raw_R" "RawTemplate".

Section Independent.
  Universe i j.
  Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, i < j.
  Context (A A' : Type@{i}) (B B' : Type@{j}).
  Context (RA : Param44.Rel@{i} A A') (RB : Param44.Rel@{j} B B').

  Definition product_twice :=
    @Datatypes.pair _ _ (prod_rel44 A A' RA A A' RA) (prod_rel44 B B' RB B B' RB).
  Definition list_twice :=
    @Datatypes.pair _ _ (list_rel44 A A' RA) (list_rel44 B B' RB).
  Definition box_twice :=
    @Datatypes.pair _ _ (Box_rel44 A A' RA) (Box_rel44 B B' RB).

  Definition tree_twice :=
    @Datatypes.pair _ _ (Tree_rel44 A A' RA) (Tree_rel44 B B' RB).

  Context (a : A) (a' : A') (ar : RA a a') (b : B) (b' : B') (br : RB b b').
  Definition pair_witness_twice :=
    @Datatypes.pair _ _ (@pair_R A A' RA A A' RA a a' ar a a' ar)
                         (@pair_R B B' RB B B' RB b b' br b b' br).
  Definition box_witness_twice :=
    @Datatypes.pair _ _ (@box_R A A' RA a a' ar) (@box_R B B' RB b b' br).
End Independent.

Section AboveTemplateDefault.
  Universe i j.
  Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, RawTemplate.u0 < i, i < j.
  Context (A A' : Type@{i}) (B B' : Type@{j}).
  Context (RA : Param44.Rel@{i} A A') (RB : Param44.Rel@{j} B B').
  Definition template_twice :=
    @Datatypes.pair _ _ (RawTemplate_rel44 A A' RA) (RawTemplate_rel44 B B' RB).
  Context (a : A) (a' : A') (ar : RA a a') (b : B) (b' : B') (br : RB b b').
  Definition template_cons_twice :=
    @Datatypes.pair _ _
      (@raw_R A A' RA a a' ar _ _ (@raw_nil_R A A' RA))
      (@raw_R B B' RB b b' br _ _ (@raw_nil_R B B' RB)).
End AboveTemplateDefault.

(* Inspect the universe instances in the kernel term, including constructor
   applications. A single polymorphic declaration used twice at one instance
   would fail this test. *)
Elpi Command check_two_instances.
Elpi Accumulate lp:{{
  func check-body term, gref ->.
  check-body (fun N T F) Ref :- !, @pi-decl N T x\ check-body (F x) Ref.
  check-body (app [_,_,_,app [pglobal Ref U|_],app [pglobal Ref V|_]]) Ref :-
    std.assert! (not(U = V)) "expected distinct universe instances".

  main [str Name, str Head] :- std.do! [
    coq.locate Name (const C), coq.env.univpoly? (const C) _,
    coq.env.const C (some Body) _, coq.locate Head Ref, check-body Body Ref
  ].
}}.
Elpi check_two_instances "product_twice" "prod_rel44".
Elpi check_two_instances "list_twice" "list_rel44".
Elpi check_two_instances "box_twice" "Box_rel44".
Elpi check_two_instances "tree_twice" "Tree_rel44".
Elpi check_two_instances "pair_witness_twice" "pair_R".
Elpi check_two_instances "box_witness_twice" "box_R".

Elpi check_two_instances "template_twice" "RawTemplate_rel44".
Elpi check_two_instances "template_cons_twice" "raw_R".

(* Force translation to supply the generated Map4 in both directions. *)
Trocq Use Tree_rel44.
Section Transfer.
  Universe i.
  Context (A A' : Type@{i}) (RA : Param44.Rel@{i} A A').
  Context (P P' : Type@{i} -> Type)
          (consume : forall X Y : Type@{i}, Param44.Rel@{i} X Y -> P' Y -> P X).
  Local Definition observe X Y (R : Param44.Rel@{i} X Y) : Param01.Rel (P X) (P' Y) :=
    mkParam01 (consume X Y R).
  Trocq Use RA observe.
  Definition tree_transfer (target : P' (Tree A')) : P (Tree A).
  Proof. trocq to (P' (Tree A')). exact target. Defined.
End Transfer.

Elpi Query derive lp:{{ coq.locate "tree_transfer" Transfer, coq.locate "Tree_rel44" Rule,
  coq.env.dependencies Transfer _ Direct, std.assert! (coq.gref.set.mem Rule Direct) "missing Tree_rel44" }}.
