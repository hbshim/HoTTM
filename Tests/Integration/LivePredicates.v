From HoTTM.Foundation Require Import Relation.

(* An imported structure can have the right names even when a different
   native plugin is generating declarations in this process. Check both. *)
Check Reflexive_Relation.type_pred.
Check Reflexive_Relation.relation_pred.
Check Reflexive_Relation.pred.
Check Reflexive_Relation.witness.
Fail Check Reflexive_Relation.witness_pred.

Module Fresh.
  Prod Inductive Reflexive_Relation := make {
    type : Type;
    relation : Relation type type;
    witness : ∏ x : type, relation x x
  }.
  Print Reflexive_Relation.type_pred.
  Print Reflexive_Relation.relation_pred.
  Print Reflexive_Relation.pred.
  Print Reflexive_Relation.witness.
  Fail Print Reflexive_Relation.witness_pred.

  Prod Inductive PointedRelation (A : Type) := pack {
    point : A;
    operation : A → A → Type;
    property : ∏ x : A, operation x x
  }.
  Fail Check PointedRelation.property_pred.
  Derive Completions PointedRelation.

  Section Computation.
    Context (A : Type) (R : Relation A A) (h : ∏ x : A, R x x) (a : A).
    Let r := Reflexive_Relation.make A R h.
    Example carrier : Reflexive_Relation.type r = A := refl _.
    Example relation : Reflexive_Relation.relation r = R := refl _.
    Example witness : Reflexive_Relation.witness r = h := refl _.
    Example reflexivity : Reflexive_Relation.pred A R = (∏ x : A, R x x) := refl _.
    Example intermediate : PointedRelation.operation_pred A R = (∑ _ : A, ∏ x : A, R x x) := refl _.
    Example remaining_point : PointedRelation.pred A R h = A := refl _.
    Example completion : property_completion A R h = A := refl _.
    Example stored_property : PointedRelation.property (PointedRelation.pack A a R h) = h := refl _.
  End Computation.
End Fresh.
