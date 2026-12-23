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
Fail Prod Inductive Recursive := { parent :> Phantom Recursive; tag : One }.
Fail Prod Inductive Recursive := { graph :> QuiverH; next : Recursive }.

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
