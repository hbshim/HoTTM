From HoTTM.Tests.Integration Require Import ForeignSorts.
From HoTTM.Foundation Require Import Equality.

Module PredicateTests.

Section IndependentFields.
  Context {X Y Z : Type}.
  (* Ordinary inductives support section discharge for standalone derivation. *)
  Inductive Independent : Type := build (x : X) (y : Y) (z : Z) : Independent.
  Derive Predicates Independent.

  Example x_pred_computes (u : X) : x_pred u = Y × Z := refl _.
  Example y_pred_computes (v : Y) : y_pred v = X × Z := refl _.
  Example z_pred_computes (w : Z) : z_pred w = X × Y := refl _.
End IndependentFields.
Fail Derive Predicates Independent.

Example independent_explicit (X Y Z : Type) (v : Y) :
  y_pred X Y Z v = X × Z := refl _.

Section DependentFields.
  Context {A : Type} {B : A → Type}.
  Section LastField.
    Context {C : ∏ x, B x → Type}.
    Local Set Implicit Arguments.
    Inductive ABC : Type := make_abc (a : A) (b : B a) (c : C a b) : ABC.
    Derive Predicates ABC.
    Derive Completions ABC.
    Derive Admissibilities ABC.

    Example a_pred_computes (x : A) : a_pred x = (∑ y : B x, C x y) := refl _.
    Example b_pred_computes (x : A) (y : B x) : b_pred x y = C x y := refl _.
    Example c_pred_computes (x : A) (y : B x) : c_pred x y = C x y := refl _.

    Example a_completion_computes (x : A) : a_completion x = (∑ y : B x, C x y) := refl _.
    Example b_completion_computes (x : A) (y : B x) : b_completion x y = C x y := refl _.
    Example c_completion_computes (x : A) (y : B x) (z : C x y) :
      c_completion x y z = 1 := refl _.
    Example a_admissible_computes : a_admissible = A := refl _.
    Example b_admissible_computes (x : A) : b_admissible x = B x := refl _.
    Example c_admissible_computes (x : A) (y : B x) : c_admissible x y = C x y := refl _.
  End LastField.

  Example inner_discharge (C : ∏ x, B x → Type) (x : A) (y : B x) :
    b_pred C x y = C x y := refl _.
End DependentFields.

Example outer_discharge (A : Type) (B : A → Type) (C : ∏ x, B x → Type)
    (x : A) (y : B x) : c_pred A B C x y = C x y := refl _.
Example admissible_discharge (A : Type) (B : A → Type) (x : A) :
  b_admissible A B x = B x := refl _.
  Structure Projected (A : Type) (B : A → Type) (C : ∏ x, B x → Type) :=
    a : A; b : B a; c : C a b.
  Example projection_arguments (A : Type) (B : A → Type) (C : ∏ x, B x → Type)
    (p : Projected A B C) : B (Projected.a p) := Projected.b p.

(* The type of result mentions family and point. Only their types mention
   carrier. The independent tag stays in the completion despite coming first. *)
Section SparseFields.
  Context (I : Type).
  Inductive Sparse : Type := sparse
    (carrier : Type) (tag : I) (family : carrier → Type)
    (point : carrier) (result : family point) : Sparse.
  Derive Predicates Sparse.
  Derive Admissibilities Sparse.

  Example sparse_tag_computes (i : I) :
    tag_pred i = (∑ T : Type, ∑ F : T → Type, ∑ x : T, F x) := refl _.
  Example sparse_family_computes (T : Type) (F : T → Type) :
    family_pred T F = (∑ _ : I, ∑ x : T, F x) := refl _.
  Example sparse_point_computes (T : Type) (x : T) :
    point_pred T x = (∑ _ : I, ∑ F : T → Type, F x) := refl _.
  Example sparse_result_computes (T : Type) (F : T → Type) (x : T) (w : F x) :
    result_pred T F x w = I := refl _.
  Example sparse_admissible_computes (T : Type) (F : T → Type) (x : T) :
    result_admissible T F x = F x := refl _.
End SparseFields.

Section Shadowing.
  Context (T : Type).
  Inductive Shadow : Type := shadow (outside : T) (T : Type) (inside : T) : Shadow.
  Derive Predicates Shadow.
  Example shadow_computes (U : Type) (v : U) : inside_pred U v = T := refl _.
End Shadowing.

(* The source also accepts named constructor binders without projections.
   Give the source implicit parameters and the two universes a strict order. *)
Polymorphic Structure Ranked@{i j | i < j} {X : Type@{i}} {Y : Type@{j}} :=
| ranked (low : X) (high : Y).
Derive Admissibilities Ranked.
Example ranked_computes@{i j k | i < j, j < k} (X : Type@{i}) (Y : Type@{j}) (x : X) :
  @Equality.eq@{k} Type@{j} (Ranked.low_pred@{i j} (Y:=Y) x) Y := refl _.
Example ranked_admissible@{i j | i < j} (X : Type@{i}) :
  @Equality.eq@{j} Type@{i} (@low_admissible@{i j} X) X := refl _.
Example final_rank@{i j | i < j} (X : Type@{i}) (Y : Type@{j}) (y : Y) :
  @Equality.eq@{j} Type@{i} (Ranked.pred@{i j} (X:=X) y) X := refl _.
Fail Check Ranked.pred@{0 0}.
Fail Check Ranked.high_pred.
Fail Check Ranked.low_pred@{0 0}.
Fail Check low_admissible@{0 0}.

Inductive Sorted@{s ; u} : Type@{u+1} := sorted (sort_field : Type@{s ; u}) : Sorted.
Derive Predicates Sorted.
Example sort_field_computes@{s ; u v w | u < v, v < w} :
  @Equality.eq@{w} Type@{v} sort_field_pred@{s ; u} Type@{s ; u} := refl _.

Monomorphic Structure Small := bit : 2; mark : 1.
Fail Check Small.bit_pred@{0}.
Example small_computes (t : 2) : Small.bit_pred t = 1 := refl _.

Section ProofField.
  Context (P : Prop).
  Inductive Evidence : Type := proof_pair (token : 1) (evidence : P) : Evidence.
  Derive Predicates Evidence.
  Derive Admissibilities Evidence.
  Example proof_field_computes (t : 1) : token_pred t = HProp.carrier P :> Type := refl _.
  Example proof_admissible_computes : evidence_admissible = HProp.carrier P :> Type := refl _.
End ProofField.

Module Type CarrierType.
  Parameter T : Type.
End CarrierType.
Module Fields (M : CarrierType).
  #[projections(primitive)] Structure Pair := pair first : M.T; second : M.T.
  Example first_computes (x y : M.T) : Pair.first (Pair.pair x y) = x := refl _.
End Fields.
Module TwoCarrier.
  Definition T := 2.
End TwoCarrier.
Module TwoFields := Fields TwoCarrier.
Example module_computes (t : TwoCarrier.T) : TwoFields.Pair.pred t = TwoCarrier.T := refl _.

Module RecursiveFields.
  (* Supplying a tail completes a link. The eliminator proves that no
     closed tail can be supplied. Named binders still have no projection. *)
  Structure Chain := | link (tail : Chain).
  Fail Check Chain.tail.
  Example required_tail : Chain.pred = Chain := refl _.
  Definition empty_chain : Chain → Zero :=
    Chain.Chain_rect (λ _ ↦ Zero) (λ _ ih ↦ ih).
  Example unroll (x : Chain) : empty_chain (Chain.link x) = empty_chain x := refl _.
  Fail Fixpoint spin (x : Chain) : Zero := spin x.

  Module Standalone.
    Inductive Chain : Type := link (tail : Chain) : Chain.
    Derive Predicates Chain.
    Derive Admissibilities Chain.
    Derive Completions Chain.
    Derive Structure Predicates Chain.
    Example terminal : pred = Chain := refl _.
    Example declared : tail_pred = Chain := refl _.
    Example admissible : tail_admissible = Chain := refl _.
    Example complete (x : Chain) : tail_completion x = One@{0} := refl _.

    Inductive Box (T : Type) : Type := box (inside : T) : Box T.
    Inductive Nested : Type := nest (child : Box Nested) : Nested.
    Derive Predicates Nested.
    Example nested_type : child_pred = Box Nested := refl _.
  End Standalone.

  Structure Tree := node A : Type; children : A → Tree.
  Derive Admissibilities Tree.
  Derive Completions Tree.
  Definition leaf : Tree@{0} := Tree.node Zero (Zero_rect (λ _ ↦ Tree)).
  Definition parent : Tree@{0} := Tree.literal {| children := λ _ ↦ leaf; A := One |}.
  Example read_child : Tree.children parent One.pt = leaf := refl _.
  Example read_open (X : Type) (k : X → Tree) : Tree.children (Tree.node X k) = k := refl _.
  Example after_arity (X : Type) : Tree.A_pred X = (X → Tree) := refl _.
  Example final (X : Type) : Tree.pred X = (X → Tree) := refl _.
  Example child_type (X : Type) : children_admissible X = (X → Tree) := refl _.
  Example done (X : Type) (k : X → Tree) : children_completion X k = One@{0} := refl _.
  Fail Definition missing_ih : Tree → Type :=
    Tree.Tree_rect (λ _ ↦ Type) (λ X k ↦ X).
  Definition copy := Tree.Tree_rect (λ _ ↦ Tree) (λ X _ ih ↦ Tree.node X ih).
  Example copy_node (X : Type) (k : X → Tree) :
    copy (Tree.node X k) = Tree.node X (λ i ↦ copy (k i)) := refl _.
  Example copy_child : Tree.children (copy parent) One.pt = copy leaf := refl _.

  (* Nested recursion supplies the container alone to the ordinary branch. *)
  Structure Rose := rose forest : List.List Rose.
  Definition tip := Rose.rose List.nil.
  Definition fork := Rose.literal {| forest := List.cons tip List.nil |}.
  Definition branches := Rose.Rose_rect (λ _ ↦ List.List Rose) (λ xs ↦ xs).
  Example forest_type : Rose.pred = List.List Rose := refl _.
  Example read_forest : Rose.forest fork = List.cons tip List.nil := refl _.
  Example branches_node (xs : List.List Rose) : branches (Rose.rose xs) = xs := refl _.

  Module Optional.
    Structure Optional := wrap child : option Optional.
    Derive Predicates Optional.
    Derive Admissibilities Optional.
    Derive Completions Optional.
    Example registered : pred = option Optional := refl _.
    Example ordinary : child_pred = option Optional := refl _.
    Example allowed : child_admissible = option Optional := refl _.
    Example finished (x : option Optional) : child_completion x = One@{0} := refl _.
  End Optional.
  Definition stop := Optional.wrap None.
  Definition more := Optional.literal {| child := Some stop |}.
  Example read_optional : Optional.child more = Some stop := refl _.
  Example nested_branch :
    Optional.Optional_rect (λ _ ↦ option Optional.Optional) (λ x ↦ x) more = Some stop := refl _.

  (* The tag is independent of the recursive field and its later law. *)
  Structure Labelled (B : Type) := pack
    tag : B;
    arity : Type;
    sub : arity → Labelled B;
    law : ∏ i : arity, sub i = sub i.
  Derive Completions Labelled.
  Derive Admissibilities Labelled.
  Section LabelledFields.
    Context (B X : Type) (k : X → Labelled B) (e : ∏ i : X, k i = k i).
    Example required (b : B) :
      Labelled.tag_pred B b = (∑ (Y : Type) (h : Y → Labelled B), ∏ i : Y, h i = h i) := refl _.
    Example remaining : Labelled.sub_pred B X k = (B × (∏ i : X, k i = k i)) := refl _.
    Example complete_sub : sub_completion B X k = Labelled.sub_pred B X k := refl _.
    Example law_type : law_admissible B X k = (∏ i : X, k i = k i) := refl _.
    Example missing_tag : Labelled.pred B X k e = B := refl _.
    Example read_law (b : B) :
      Labelled.law (@Labelled.literal B {| arity := X; sub := k; tag := b; law := e |}) = e := refl _.
  End LabelledFields.

  (* The recursive occurrence can change an implicit parameter. *)
  Structure Growing {B : Type} := pack
    label : B;
    next : option (@Growing (option B)).
  Definition inner : @Growing (option One) := Growing.pack None None.
  Definition outer := @Growing.literal One {| label := One.pt; next := Some inner |}.
  Example next_child : Growing.next outer = Some inner := refl _.
  Example next_type {B : Type} (b : B) :
    Growing.label_pred b = option (@Growing (option B)) := refl _.
  Example next_pred {B : Type} (x : option (@Growing (option B))) :
    Growing.pred x = B := refl _.

  Module Annotated.
    Section Parameters.
      Context (B : Type).
      Structure Annotated := pack mark : B; ar : Type; branch : ar → Annotated.
      Example inside (X : Type) (k : X → Annotated) : pred X k = B := refl _.
    End Parameters.
    Example discharged (B X : Type) (k : X → Annotated B) : pred B X k = B := refl _.
  End Annotated.

  Structure Ranked@{i j | i < j} : Type@{j} := node D : Type@{i}; down : D → Ranked.
  Derive Completions Ranked.
  Fail Check Ranked.pred@{0 0}.
  Fail Check down_completion@{0 0}.
  Section Levels.
    Universes u v. Constraint u < v.
    Example ranked (X : Type@{u}) : Ranked.pred@{u v} X = (X → Ranked@{u v}) := refl _.
    Example ranked_done (X : Type@{u}) (k : X → Ranked@{u v}) :
      down_completion@{u v} X k = One@{0} := refl _.
    Universe w. Constraint v < w.
    Example small_tag (B : Type@{u}) (X : Type@{v}) :
      sub_admissible@{u v w} B X = (X → Labelled@{u v w} B) := refl _.
    Example large_tag (B : Type@{v}) (X : Type@{u}) :
      sub_admissible@{v u v} B X = (X → Labelled@{v u v} B) := refl _.
  End Levels.
  Print Assumptions empty_chain.
  Print Assumptions copy_node.
  Print Assumptions read_law.
  Print Assumptions ranked.
End RecursiveFields.

Module Rejections.
  Definition taken_pred := 1.
  Fail Structure Clash := make_clash available : 2; taken : 1; taken_pred : 1.
  Fail Import Clash.
  Fail Check Clash.available_pred.
  Fail Check Clash.
  Fail Check make_clash.
  Fail Check Clash_rect.
  Fail Check available.
  Fail Check taken.
  Fail Check available_pred.
  (* The failed wrapper released every name. An ordinary inductive reserves
     only its native names and a failed standalone derivation leaves it usable. *)
  Inductive Clash : Type := make_clash (available : 2) (taken : 1) : Clash.
  Fail Check available_pred.
  Fail Derive Predicates Clash.
  Fail Check available_pred.
  Fail Derive Predicates taken_pred.
  Fail Derive Predicates Zero.
  Fail Derive Predicates One.
  Fail Derive Predicates Two.
  Fail Derive Predicates Fin.

  Definition Occupied := 1.
  Fail Structure Occupied := local_field : 2.
  Fail Import Occupied.
  Module UsedModule.
    Definition existing := 1.
  End UsedModule.
  Fail Structure UsedModule := local_field : 2.
  Example module_survives : UsedModule.existing = 1 := refl _.

  Fail Structure Choice := | choose_left (l : 1) | choose_right (pred : 2).
  Fail Check Choice.
  Fail Check choose_right.
  Fail Structure Negative := test : Negative → One.
  Fail Check Negative.test.
  Fail Structure TooSmall : Type@{0} := | node (A : Type) (k : A → TooSmall).
  Fail Check TooSmall.
  Fail Inductive Hidden : Prop := hide (T : Type) (tail : Hidden) : Hidden.
  Fail Derive Predicates ForeignTests.Hidden.
  Inductive Indexed : 1 → Type := ix (i : 1) : Indexed i.
  Derive Predicates Indexed.
  Example indexed_local : i_pred = One := refl _.
  CoInductive Stream := next (elem : 2) (rest : Stream).
  Fail Derive Predicates Stream.
  Inductive Anon : Type := anonymous : 1 → Anon.
  Fail Derive Predicates Anon.
  Inductive Repeated : Type := repeated (slot : 2) (slot : 1) : Repeated.
  Fail Derive Predicates Repeated.
  Inductive WithLet : Type := stored (supplied : 1) (copied := supplied) : WithLet.
  Fail Derive Predicates WithLet.
  Fail Structure Even := | even (odd_part : Odd) with Odd := | odd (even_part : Even).
  Fail Check Odd.
  Inductive Even := even (odd_part : Odd) : Even with Odd := | odd (even_part : Even) : Odd.
  Fail Derive Predicates Even.
  Section Template.
    Unset Universe Polymorphism.
    #[universes(template)] Inductive TemplatePair (A B : Type) : Type := make (l : A) (r : B) : TemplatePair A B.
    Fail Derive Predicates TemplatePair.
  End Template.
  Fail Derive Predicates ForeignTests.WithStrict.
  Fail Check strict_evidence_pred.
End Rejections.
End PredicateTests.

Module ExplicitABC.
Section Fields.
  Context {A : Type} {B : A → Type} {C : ∏ x, B x → Type}.
  Inductive ABC : Type := make_abc (a : A) (b : B a) (c : C a b) : ABC.
  Fail Check a_pred.
  Derive Predicates ABC.

  Example same_a (x : A) : a_pred x = PredicateTests.a_pred A B C x := refl _.
  Example same_b (x : A) (y : B x) : b_pred x y = PredicateTests.b_pred A B C x y := refl _.
  Example same_c (x : A) (y : B x) : c_pred x y = PredicateTests.c_pred A B C x y := refl _.
End Fields.
End ExplicitABC.
