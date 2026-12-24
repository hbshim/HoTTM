From HoTTM.Foundation Require Import Quiver.
Local Open Scope eq_scope.

(* The two declarations intentionally share all binder and constructor names.
   The importing regression compares their unreduced declarations. *)
Module Generated.
  Prod Inductive Shape := pack { graph :> QuiverH; point : Obj }.
End Generated.

Module Control.
  Module Shape.
    Inductive Shape := pack { Obj :> Type; Hom : EndoRelation Obj; point : Obj }.
    Definition graph (s : Shape) : QuiverH := QuiverH.Build_QuiverH (Obj s) (Hom s).
    #[reversible] Coercion graph : Shape >-> QuiverH.
    Derive Structure Predicates Shape.
  End Shape.
  Export Shape (Shape).
  Export (coercions) Shape.
End Control.

Import Generated.
Example point_type (p : Shape) : QuiverH.Obj p := Shape.point p.
Example opened (p : Shape) : QuiverH.Hom p = Shape.Hom p := refl _.
Example reconstructed (A : Type) (H : EndoRelation A) (x : A) :
  Shape.graph (Shape.pack A H x) = QuiverH.Build_QuiverH A H := refl _.
Example families (A : Type) : Shape.Obj_pred A = Control.Shape.Obj_pred A := refl _.
Example repacked (p : Shape) : Shape.pack (Shape.Obj p) (Shape.Hom p) (Shape.point p) = p.
Proof. destruct p as [A H x]. exact (refl _). Defined.
Fail Check (λ p : Shape ↦ p.(Shape.graph)).
Check (λ p : Shape ↦ p.(Shape.point)).
Fail Check Shape.graph_pred.
Fail Check ShapeStructure.graph.

Prod Inductive WithData (P : QuiverH → Type) := pack {
  graph :> QuiverH;
  extra : P graph
}.
Derive Admissibilities WithData.
Derive Completions WithData.
Section DependentFields.
  Context (P : QuiverH → Type) (s : WithData P) (A : Type) (H : EndoRelation A).
  Example dependent : P s := WithData.extra s.
  Example open_graph :
    WithData.graph s = QuiverH.Build_QuiverH (WithData.Obj s) (WithData.Hom s) := refl _.
  Example extra_on_pack (x : P (QuiverH.Build_QuiverH A H)) :
    WithData.extra (WithData.pack P A H x) = x := refl _.
  Example predicate : WithData.pred P A H = P (QuiverH.Build_QuiverH A H) := refl _.
  Example admissible : extra_admissible P A H = WithData.pred P A H := refl _.
  Example completion : Hom_completion P A H = WithData.pred P A H := refl _.
  Example fixed : WithDataStructure.pred P s = P s := refl _.
End DependentFields.

(* A later parent can itself take the earlier parent as a parameter. *)
Prod Inductive Over (G : QuiverH) := { vertex : G }.
Prod Inductive Tower := {
  graph {| Vertex ::= Obj; edge := Hom |} :> QuiverH;
  selected :> Over graph;
  loop : edge (Over.vertex selected) vertex
}.
Example project_twice (t : Tower) : Over.vertex (Tower.selected t) = Tower.vertex t := refl _.
Example loop_type (t : Tower) : QuiverH.Hom t (Tower.vertex t) (Tower.vertex t) := Tower.loop t.

Module Scoped.
  Section Parameters.
    Context (P : QuiverH → Type).
    Prod Inductive Scoped := pack { graph :> QuiverH; extra : P graph }.
    Definition inside (s : Scoped) : P s := extra s.
  End Parameters.
  Definition outside (P : QuiverH → Type) (s : Scoped P) : P s := extra s.
End Scoped.
Export Scoped (Scoped).
Export (coercions) Scoped.

(* The parameter occurs only in the removed definition. End must retain
   it so that the receiver determines the parent's argument. *)
Prod Inductive Phantom (A : Type) := { value : One }.
Module Tagged.
  Section TagParameter.
    Context (A : Type) (unused : One).
    Prod Inductive Tagged := { parent :> Phantom A; tag : One }.
  End TagParameter.
  Example phantom (A : Type) (t : Tagged A) : Phantom A := t.
  Example phantom_parent (A : Type) (t : Tagged A) : parent t = Phantom.Build_Phantom A (value t) := refl _.
End Tagged.

(* The self-reference occurs only in the reconstructed parent's type.
   Neither a parent argument nor an induction hypothesis survives. *)
Prod Inductive Erased := { parent :> Phantom Erased; tag : One }.
Definition erased := Erased.literal {| value := One.pt; tag := One.pt |}.
Example erased_parent (s : Erased) :
  Erased.parent s = Phantom.Build_Phantom Erased (Erased.value s) := refl _.
Example erased_case :
  Erased.Erased_rect (λ _ ↦ One) (λ v _ ↦ v) erased = One.pt := refl _.
Example erased_pred (v : One) : Erased.value_pred v = One := refl _.

(* Here the parent is independent of the recursion. Only next adds an IH. *)
Prod Inductive Recursive := { graph :> QuiverH; next : Recursive }.
Definition no_recursive : Recursive → Zero :=
  Recursive.Recursive_rect (λ _ ↦ Zero) (λ _ _ _ ih ↦ ih).
Example recursive_step (G : QuiverH) (s : Recursive) :
  no_recursive (Recursive.Build_Recursive (QuiverH.Obj G) (QuiverH.Hom G) s) =
  no_recursive s := refl _.
Example flat_pred (s : Recursive) : Recursive.pred s = (∑ X : Type, EndoRelation X) := refl _.
Example fixed_pred : RecursiveStructure.pred = Recursive := refl _.

(* Substituting Wrapped in the parent's stored field leaves real recursion.
   The option is a field. The rebuilt Slot remains a transparent coercion. *)
Prod Inductive Slot (X : Type) := { slot : option X }.
Prod Inductive Wrapped := { base :> Slot Wrapped; tag : One }.
Derive Admissibilities Wrapped.
Derive Completions Wrapped.
Definition tip := Wrapped.literal {| slot := None; tag := One.pt |}.
Definition stem := @Wrapped.literal {| tag := One.pt; slot := Some tip |}.
Example read_slot : Wrapped.slot stem = Some tip := refl _.
Example inherited_slot (s : Wrapped) : Slot.slot s = Wrapped.slot s := refl _.
Example rebuilt_slot : Wrapped.base stem = Slot.Build_Slot Wrapped (Some tip) := refl _.
Example slot_predicate (x : option Wrapped) : Wrapped.slot_pred x = One := refl _.
Example slot_type : slot_admissible = option Wrapped := refl _.
Example slot_missing (t : One) : Wrapped.pred t = option Wrapped := refl _.
Example missing_slot_completion (t : One) : tag_completion t = option Wrapped := refl _.
Example nested_case :
  Wrapped.Wrapped_rect (λ _ ↦ option Wrapped) (λ x _ ↦ x) stem = Some tip := refl _.
Definition fixed_tag (s : Wrapped) :=
  @WrappedStructure.literal (Wrapped.base s) {| tag := Wrapped.tag s |}.
Example read_tag : WrappedStructure.tag (fixed_tag stem) = One.pt := refl _.
Fail Check Wrapped.base_pred.
Fail Check Wrapped.literal {| slot := None; base := Wrapped.base tip; tag := One.pt |}.
Fail Check @Wrapped.literal {| base := Wrapped.base tip; tag := One.pt |}.

Prod Inductive Contra (X : Type) := { test : X → One }.
Fail Prod Inductive Negative := { base :> Contra Negative; tag : One }.
Fail Check Negative.
Fail Check NegativeStructure.
Fail Check Negative.base.
Print Assumptions erased_case.
Print Assumptions no_recursive.
Print Assumptions inherited_slot.
Print Assumptions nested_case.

#[projections(primitive)] Prod Inductive Primitive := { graph :> QuiverH; pt : Obj }.
Example primitive_open (p : Primitive) : QuiverH.Hom p = Primitive.Hom p := refl _.
Monomorphic Prod Inductive Mono := { graph :> QuiverH; pt : Obj }.
Example mono_open (p : Mono) : Mono.graph p = QuiverH.Build_QuiverH (Mono.Obj p) (Mono.Hom p) := refl _.
Prod Inductive Forward := { #[reversible=no] graph :> QuiverH; pt : Obj }.
Prod Inductive Anonymous := { _ :> QuiverH; pt : Obj }.
Example unnamed (p : Anonymous) : Anonymous.Obj p := Anonymous.pt p.
Prod Inductive Bundled := { #[unflatten] graph :> QuiverH; pt : graph }.
Prod Inductive Stored := { graph : QuiverH; pt : graph }.

Section Levels.
  Universes i j. Constraint i < j.
  Check (Shape.graph@{i j} : Shape@{i j} → QuiverH@{i j}).
  Check (Shape.graph@{j i} : Shape@{j i} → QuiverH@{j i}).
End Levels.
Print Assumptions opened.
Print Assumptions reconstructed.
Print Assumptions families.
Print Assumptions dependent.
Print Assumptions predicate.
Print Assumptions project_twice.
Print Assumptions Tagged.phantom_parent.
