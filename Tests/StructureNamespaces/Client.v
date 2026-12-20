From HoTTM.Foundation Require Import Equality.
From HoTTMNamespaceTests Require Import Public.

(* The re-export opens the type names and the carrier coercion. *)
Fail Check operation.
Fail Check property.
Fail Check pack.
Fail Check PointedRelation_rect.
Fail Check operation_pred.
Fail Check Structures.IdempotentFamily.
Example exported_inductive (I : Type) :
  IdempotentFamily I = Structures.IdempotentFamily.IdempotentFamily I := refl _.

Section UseBoth.
  Context {I A : Type} (s : IdempotentFamily I) (r : PointedRelation A).

  Definition apply_operation (i : I) (x : s) : IdempotentFamily.type s :=
    IdempotentFamily.operation s i x.
  Definition related (x y : A) : Type := PointedRelation.operation r x y.
  Example idempotent (i : I) (x : s) :
    apply_operation i (apply_operation i x) = apply_operation i x.
  Proof. exact (IdempotentFamily.property s i x). Defined.
  Example reflexive (x : A) : related x x.
  Proof. exact (PointedRelation.property r x). Defined.

  Fail Check PointedRelation.operation s.
  Fail Check IdempotentFamily.property r.
End UseBoth.

Module BothOpen.
  Import IdempotentFamily PointedRelation.
  Example family_field {I} (s : IdempotentFamily I) :
    I → IdempotentFamily.type s → IdempotentFamily.type s := IdempotentFamily.operation s.
  Example relation_field {A} (r : PointedRelation A) :
    A → A → Type := PointedRelation.operation r.
  Example open_operation {A} (r : PointedRelation A) : operation r = PointedRelation.operation r :=
    refl _.
End BothOpen.

Module ReverseOrder.
  Import PointedRelation IdempotentFamily.
  Module Rel := PointedRelation.
  Example open_operation {I} (s : IdempotentFamily I) : operation s = IdempotentFamily.operation s :=
    refl _.
  Example family_field {I} (s : IdempotentFamily I) : IdempotentFamily.type s = s.(IdempotentFamily.type) :=
    refl _.
  Example alias_field {A} (r : PointedRelation A) : Rel.operation r = PointedRelation.operation r :=
    refl _.
End ReverseOrder.

Module ThroughExport.
  Import Public.OpenFields.
  Example family_field {I} (s : IdempotentFamily I) (i : I) (x : s) :
    IdempotentFamily.operation s i (IdempotentFamily.operation s i x) = IdempotentFamily.operation s i x :=
    IdempotentFamily.property s i x.
  Example relation_field {A} (r : PointedRelation A) : ∏ x : A, PointedRelation.operation r x x :=
    PointedRelation.property r.
End ThroughExport.

Module WithConstructors.
  Import PointedRelation(PointedRelation(..)).
  Check pack.
  Check PointedRelation_rect.
  Fail Check operation.
  Fail Check property_pred.
  Example constructor_computes (A : Type) (a : A) (R : A → A → Type) (h : ∏ x, R x x) :
    PointedRelation.point (pack A a R h) = a := refl _.
End WithConstructors.

Module DependentArguments.
  Import Structures.Families.
  Example fibre_application {A} (B : A → Type) (s : FibreMap B) (i : A) (x : B i) :
    FibreMap.apply_at s x = @FibreMap.apply_at A B s i x := refl _.
  Example default_constructor {A} (B : A → Type) (f : ∏ i, B i → B i) (i : A) (x : B i) :
    FibreMap.apply_at (@FibreMap.Build_FibreMap A B f) (i := i) x = f i x := refl _.
End DependentArguments.

(* The enclosing module supplies the namespace. Its selective export opens
   just the type. Compare the native fields and both predicate families. *)
Module GraphClient.
  Fail Check Morphism.
  Check Graphs.Morphism.Morphism.
  Check Graphs.Morphism.hom.
  Import Graphs.
  Fail Check obj.
  Fail Check hom.
  Fail Check pred.
  Definition copy@{i j k l |} {G : Graph@{i j}} {H : Graph@{k l}} (m : Morphism G H) :
      Manual.Manual G H :=
    Manual.Build_Manual G H (Morphism.obj m) (@Morphism.hom G H m).
  Example objects {G H} (m : Morphism G H) : Manual.obj (copy m) = Morphism.obj m := refl _.
  Example arrows {G H} (m : Morphism G H) {x y : G} (e : Graph.hom G x y) :
    Manual.hom (copy m) e = Morphism.hom m e := refl _.
  Example completion (G H : Graph) (u : G → H) :
    Morphism.obj_pred G H u = Manual.obj_pred G H u := refl _.
  Example terminal (G H : Graph) (u : G → H) :
    Morphism.pred G H u = Manual.pred G H u := refl _.
  Import Morphism (Morphism(..)).
  Check Build_Morphism.
  Check Morphism_rect.
  Fail Check hom.
End GraphClient.

Module SectionClient.
  Module F := Fibre.
  Fail Check Fibre.pred@{Set Set}.
  Fail Check Fibre.Fibre@{Set Set}.
  Example generalized@{i j | i < j} {A : Type@{i}} (B : A → Type@{j})
      (I : Type@{i}) (a : A) (f : I → B a) (k : I) :
    F.value (F.literal {| base := a; value := f |} : Fibre B I) (k := k) = f k := refl _.
  Example explicit_generalized@{i j | i < j} {A : Type@{i}} (B : A → Type@{j})
      (I : Type@{i}) (a : A) (f : I → B a) :
    @F.literal A B I {| value := f; base := a; |} = @F.pack A B I a f := refl _.
  Example generalized_predicate@{i j h | i < j, j < h} {A : Type@{i}} (B : A → Type@{j})
      (I : Type@{i}) (a : A) :
    @Equality.eq@{h} Type@{j} (F.pred@{i j} B I a) (I → B a) := refl _.
  Derive Completions Fibre.
  Example retained_implicit {A} (B : A → Type) (I : Type) (a : A) :
    base_completion B I a = F.base_pred B I a := refl _.
End SectionClient.

Section Computation.
  Context (I X : Type) (f : I → X → X)
          (h : ∏ (i : I) (x : X), f i (f i x) = f i x).
  Let s := IdempotentFamily.pack I X f h.
  Example carrier_computes : IdempotentFamily.type s = X := refl _.
  Example operation_computes : IdempotentFamily.operation s = f := refl _.
  Example property_computes : IdempotentFamily.property s = h := refl _.
  Example coercion_computes : (s : Type) = X := refl _.
  Example carrier_completion_computes :
    IdempotentFamily.type_pred I X =
      (∑ g : I → X → X, ∏ (i : I) (x : X), g i (g i x) = g i x) := refl _.
  Example record_literal_computes :
    IdempotentFamily.literal {| type := X; operation := f;
       property := h |} = s := refl _.
End Computation.

Section RelComputation.
  Context (A : Type) (a : A) (R : A → A → Type) (h : ∏ x : A, R x x).
  Let r := PointedRelation.pack A a R h.
  Example point_computes : PointedRelation.point r = a := refl _.
  Example relation_computes : PointedRelation.operation r = R := refl _.
  Example reflexivity_computes : PointedRelation.property r = h := refl _.
  Example eliminator_computes (P : PointedRelation A → Type)
      (k : ∏ (b : A) (S : A → A → Type) (p : ∏ x : A, S x x), P (PointedRelation.pack A b S p)) :
    PointedRelation.PointedRelation_rect A P k r = k a R h := refl _.
End RelComputation.

Example family_cumulative@{i u v | u < v} (I : Type@{i}) (s : IdempotentFamily@{i u} I) :
  IdempotentFamily@{i v} I := s.
Fail Definition family_downcast@{i u v | u < v} (I : Type@{i}) (s : IdempotentFamily@{i v} I) :
  IdempotentFamily@{i u} I := s.

Example packed_universes@{i u k h | i <= k, u <= k, k < h} (I : Type@{i}) (X : Type@{u}) :
  @Equality.eq@{h} Type@{k} (IdempotentFamily.type_pred@{i u k} I X)
    (Sig@{k} (I → X → X)
       (fun f => ∏ (j : I) (x : X), @Equality.eq@{u} X (f j (f j x)) (f j x))) := refl _.

Definition rebuild {A} (r : PointedRelation A) : PointedRelation A :=
  PointedRelation.pack A (PointedRelation.point r) (PointedRelation.operation r) (PointedRelation.property r).
Fail Definition eta_by_refl {A} (r : PointedRelation A) : rebuild r = r := refl _.
Example eta_by_elimination {A} (r : PointedRelation A) : rebuild r = r.
Proof. elim r using PointedRelation.PointedRelation_rect. intros x op h. exact (refl _). Defined.

Module SameLabel.
  Inductive Token := token.
  Module Token.
    Definition inhabitant : Token := token.
  End Token.
  Example same_label_computes : Token.inhabitant = (token : Token) := refl _.
End SameLabel.

Section SectionBoundary.
  Context (A : Type).
  Fail Prod Inductive InsideSection := { field : A }.
  Fail Check InsideSection.field.
  Example use_in_section (s : PointedRelation A) : A := PointedRelation.point s.
End SectionBoundary.

From HoTTMNamespaceTests Require Import Naming.

(* Compare the default outputs in a client of the minimal two-field interface.
   Standalone derivation uses this module, even for an imported inductive. *)
Module ComparePredicates.
  Derive Predicates HProp.
  Example both_families_compute@{u v | u < v} :
    @Equality.eq@{v} (Type@{u} → Type@{u}) carrier_pred@{u} witness_pred@{u} := refl _.
  Example predicate_computes@{u v | u < v} :
    @Equality.eq@{v} (Type@{u} → Type@{u}) witness_pred@{u} HProp.pred@{u} := refl _.
  Example imported_witness (P : HProp) (x y : P) : x = y := HProp.witness P x y.
End ComparePredicates.
Check HProp.carrier_pred.
Fail Check HProp.witness_pred.
Fail Check PointedRelation.property_pred.

Module CompareCompletions.
  Derive Completions PointedRelation.
  Example remaining_point (A : Type) (R : A → A → Type) (h : ∏ x : A, R x x) :
    property_completion A R h = PointedRelation.pred A R h := refl _.
End CompareCompletions.

Module MixedAlias := MixedFields.

Section LiteralClient.
  Universes i j k. Constraint Set < i, Set < j, Set < k.
  Context {A : Type@{i}} {B : Type@{j}} (R : A → B → Type@{k}) (x : A) (y : B) (h : R x y).
  Let r : MixedFields R := MixedFields.literal {| evidence := h; second := y; first := x |}.
  Example literal_is_native : r = {| MixedFields.first := x; MixedFields.second := y;
                                     MixedFields.evidence := h |} := refl _.
  Example aliases_compute : MixedAlias.literal {| first := x; second := y; evidence := h |} = r := refl _.
  Example omitted_fields : (MixedFields.literal {| evidence := h |} : MixedFields R) = r := refl _.
  Example constructor_uses_parameters : MixedFields.make (A := A) (B := B) R x y h = r := refl _.
  Example explicit_constructor : @MixedFields.make A B R x y h = r := refl _.
  Example terminal_completion : MixedFields.pred R x y = R x y := refl _.
  Example first_completion : MixedFields.first_pred R x = (∑ z : B, R x z) := refl _.
  Example projected_proof : MixedFields.evidence r = h := refl _.
  Example explicit_projection : @MixedFields.evidence A B R r = h := refl _.
  Definition nested_literal : PointedRelation (MixedFields R) :=
    PointedRelation.literal {| point := MixedFields.literal {| first := x; second := y; evidence := h |};
                              operation := λ _ _ ↦ One; property := λ _ ↦ One.pt |}.
  Example nested_computes : PointedRelation.point nested_literal = r := refl _.
End LiteralClient.
