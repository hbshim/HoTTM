From HoTTM.Foundation Require Import Relation.

(* An imported structure can have the right names even when a different
   native plugin is generating declarations in this process. Check both. *)
Check ReflexiveRelation.relation_pred.
Check ReflexiveRelation.pred.
Check ReflexiveRelation.witness.
Fail Check ReflexiveRelation.witness_pred.

(* Imported names, notation and projections compute with open arguments. *)
Section MathematicalNames.
  Context (A : Type) (a : A) (h : ∏ x y : A, x = y).
  Let P : HProp := HProp.literal {| carrier := A; witness := h |}.
  Example witness_on_carrier : HProp.witness P = h := refl _.
  Example carrier_completion : HProp.carrier_pred A = is_prop A := refl _.
  Example fixed_inverse (B : Type) (f : A → B) (g : B → A) (u : unit f g) :
    @LeftInverse.inverse _ _ f {| LeftInverse.inverse := g; LeftInverse.unit := u |} = g := refl _.
  Example center_condition : ContractibleType.pred A a = (∏ x : A, a = x) := refl _.
End MathematicalNames.
Fail Check Equivalence.eqvInv.
Fail Check Logic.hProp.type.
Fail Check Homotopy.islinv.

Module Fresh.
  Prod Inductive Reflexive_Relation := make {
    type : Type;
    relation : EndoRelation type;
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
    Context (A : Type) (R : EndoRelation A) (h : ∏ x : A, R x x) (a : A).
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

From HoTTM.Infra Require Import TrocqBridge.
Module CategoryTransfer.
  (* Field names belong to the child. Its two coercions still recover the
     original category and quiver used by the transfer graph. *)
  Prod Inductive Pointed := {
    category {| Obj; Arrow ::= Hom; id_at := identity; compose;
                left_unit; right_unit; assoc |} :> Category;
    point : Obj;
    loop : Arrow point point;
    fixed : loop = id_at point
  }.
  Example arrows (P : Pointed) : Pointed.Arrow P = QuiverH.Hom P := refl _.
  Fail Check Pointed.Hom.
  Fail Check Pointed.id_at.

  Definition category_graph : Param40.Rel Category QuiverH :=
    Fun.toParam Category.quiver.
  Trocq Use category_graph.
  Trocq Print Translations Category.
  Example forward (C : Category) :
    Map4.map _ (Param40.covariant _ _ category_graph) C = Category.quiver C := refl _.
  Example graph (C : Category) (Q : QuiverH) :
    category_graph C Q = ((C : QuiverH) = Q) := refl _.
  Example inherited (P : Pointed) (Q : QuiverH) :
    category_graph P Q = ((P : QuiverH) = Q) := refl _.
  Example type_unit : 1%type := One.pt.
  Example natural_unit : 1%nat = 1%nat := refl _.
End CategoryTransfer.
