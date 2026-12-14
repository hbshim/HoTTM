From HoTTM.Foundation Require Import Equality.

Module PredicateTests.

Section IndependentFields.
  Context {X Y Z : Type}.
  (* Ordinary inductives support section discharge for standalone derivation. *)
  Inductive Independent := { x : X; y : Y; z : Z }.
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
    Inductive ABC := { a : A; b : B a; c : C a b }.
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
Example projection_arguments (A : Type) (B : A → Type) (C : ∏ x, B x → Type)
    (p : ABC (A:=A) (B:=B) (C:=C)) : B (a p) := b p.

(* The type of result mentions family and point. Only their types mention
   carrier. The independent tag stays in the completion despite coming first. *)
Section SparseFields.
  Context (I : Type).
  Inductive Sparse := {
    carrier : Type;
    tag : I;
    family : carrier → Type;
    point : carrier;
    result : family point
  }.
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
  Inductive Shadow := shadow (outside : T) (T : Type) (inside : T).
  Derive Predicates Shadow.
  Example shadow_computes (U : Type) (v : U) : inside_pred U v = T := refl _.
End Shadowing.

(* The source also accepts named constructor binders without projections.
   Give the source implicit parameters and the two universes a strict order. *)
Polymorphic Prod Inductive Ranked@{i j | i < j} {X : Type@{i}} {Y : Type@{j}} :=
| ranked (low : X) (high : Y).
Derive Admissibilities Ranked.
Example ranked_computes@{i j k | i < j, j < k} (X : Type@{i}) (Y : Type@{j}) (x : X) :
  @Equality.eq@{k} Type@{j} (Ranked.low_pred@{i j} (Y:=Y) x) Y := refl _.
Example ranked_admissible@{i j | i < j} (X : Type@{i}) :
  @Equality.eq@{j} Type@{i} (@low_admissible@{i j} X) X := refl _.
Example final_rank@{i j | i < j} (X : Type@{i}) (Y : Type@{j}) (y : Y) :
  @Equality.eq@{j} Type@{i} (Ranked.pred@{i j} (X:=X) y) X := refl _.
Fail Check Ranked.pred@{Set Set}.
Fail Check Ranked.high_pred.
Fail Check Ranked.low_pred@{Set Set}.
Fail Check low_admissible@{Set Set}.

Inductive Sorted@{s ; u} := { sort_field : Type@{s ; u} }.
Derive Predicates Sorted.
Example sort_field_computes@{s ; u v w | u < v, v < w} :
  @Equality.eq@{w} Type@{v} sort_field_pred@{s ; u} Type@{s ; u} := refl _.

Monomorphic Prod Inductive Small := { bit : 2; mark : 1 }.
Fail Check Small.bit_pred@{Set}.
Example small_computes (t : 2) : Small.bit_pred t = 1 := refl _.

Section ProofField.
  Context (P : Prop).
  Inductive Evidence := { token : 1; evidence : P }.
  Derive Predicates Evidence.
  Derive Admissibilities Evidence.
  Example proof_field_computes (t : 1) : token_pred t = P :> Set := refl _.
  Example proof_admissible_computes : evidence_admissible = P :> Set := refl _.
End ProofField.

Module Type CarrierType.
  Parameter T : Type.
End CarrierType.
Module Fields (M : CarrierType).
  #[projections(primitive)] Prod Inductive Pair := pair { first : M.T; second : M.T }.
  Example first_computes (x y : M.T) : Pair.first (Pair.pair x y) = x := refl _.
End Fields.
Module TwoCarrier.
  Definition T := 2.
End TwoCarrier.
Module TwoFields := Fields TwoCarrier.
Example module_computes (t : TwoCarrier.T) : TwoFields.Pair.pred t = TwoCarrier.T := refl _.

Module Rejections.
  Definition taken_pred := 1.
  Fail Prod Inductive Clash := make_clash { available : 2; taken : 1; taken_pred : 1 }.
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
  Inductive Clash := make_clash { available : 2; taken : 1 }.
  Fail Check available_pred.
  Fail Derive Predicates Clash.
  Fail Check available_pred.
  Fail Derive Predicates taken_pred.
  Fail Derive Predicates Zero.
  Fail Derive Predicates One.One.
  Fail Derive Predicates Two.Two.
  Fail Derive Predicates Nat.Fin.

  Definition Occupied := 1.
  Fail Prod Inductive Occupied := { local_field : 2 }.
  Fail Import Occupied.
  Module UsedModule.
    Definition existing := 1.
  End UsedModule.
  Fail Prod Inductive UsedModule := { local_field : 2 }.
  Example module_survives : UsedModule.existing = 1 := refl _.

  Fail Prod Inductive Choice := choose_left (l : 1) | choose_right (r : 2).
  Fail Check Choice.
  Fail Check choose_right.
  Fail Prod Inductive Chain := link (tail : Chain).
  Fail Check Chain.
  Fail Check link.
  Inductive Chain := link (tail : Chain).
  Fail Derive Predicates Chain.
  Inductive Box (T : Type) := box (inside : T).
  Inductive Nested := nest (child : Box Nested).
  Fail Derive Predicates Nested.
  Inductive Indexed : 1 → Type := ix (i : 1) : Indexed i.
  Fail Derive Predicates Indexed.
  CoInductive Stream := next (elem : 2) (rest : Stream).
  Fail Derive Predicates Stream.
  Inductive Anon := anonymous : 1 → Anon.
  Fail Derive Predicates Anon.
  Inductive Repeated := repeated (slot : 2) (slot : 1).
  Fail Derive Predicates Repeated.
  Inductive WithLet := { supplied : 1; copied := supplied }.
  Fail Derive Predicates WithLet.
  Fail Prod Inductive Even := even (odd_part : Odd) with Odd := odd (even_part : Even).
  Fail Check Odd.
  Inductive Even := even (odd_part : Odd) with Odd := odd (even_part : Even).
  Fail Derive Predicates Even.
  Section Template.
    Unset Universe Polymorphism.
    #[universes(template)] Inductive TemplatePair (A B : Type) := make (l : A) (r : B).
    Fail Derive Predicates TemplatePair.
  End Template.
  Inductive StrictTruth : SProp := strict_intro.
  Inductive WithStrict := { strict_evidence : StrictTruth }.
  Fail Derive Predicates WithStrict.
End Rejections.
End PredicateTests.

Module ExplicitABC.
Section Fields.
  Context {A : Type} {B : A → Type} {C : ∏ x, B x → Type}.
  Inductive ABC := { a : A; b : B a; c : C a b }.
  Fail Check a_pred.
  Derive Predicates ABC.

  Example same_a (x : A) : a_pred x = PredicateTests.a_pred A B C x := refl _.
  Example same_b (x : A) (y : B x) : b_pred x y = PredicateTests.b_pred A B C x y := refl _.
  Example same_c (x : A) (y : B x) : c_pred x y = PredicateTests.c_pred A B C x y := refl _.
End Fields.
End ExplicitABC.
