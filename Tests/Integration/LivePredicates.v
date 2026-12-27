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
Fail Check PointwiseEquality.islinv.

Module Fresh.
  Prod Inductive Reflexive_Relation := make
    type : Type;
    relation : EndoRelation type;
    witness : ∏ x : type, relation x x.
  Print Reflexive_Relation.type_pred.
  Print Reflexive_Relation.relation_pred.
  Print Reflexive_Relation.pred.
  Print Reflexive_Relation.witness.
  Fail Print Reflexive_Relation.witness_pred.

  Prod Inductive PointedRelation (A : Type) := pack
    point : A;
    operation : A → A → Type;
    property : ∏ x : A, operation x x.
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

  (* Require both recursive declaration paths in the editor's own process. *)
  Prod Inductive Tree := node A : Type; children : A → Tree.
  Definition leaf : Tree@{Set} := Tree.node Zero (Zero_rect (λ _ ↦ Tree)).
  Definition parent : Tree@{Set} := Tree.literal {| A := One; children := λ _ ↦ leaf |}.
  Definition copy := Tree.Tree_rect (λ _ ↦ Tree) (λ X _ ih ↦ Tree.node X ih).
  Example copied : Tree.children (copy parent) One.pt = copy leaf := refl _.
  Example branches (X : Type) : Tree.pred X = (X → Tree) := refl _.

  Prod Inductive Slot (X : Type) := slot : option X.
  Prod Inductive Wrapped := base :> Slot Wrapped; tag : One.
  Definition tip := Wrapped.literal {| slot := None; tag := One.pt |}.
  Example inherited (x : Wrapped) : Slot.slot x = Wrapped.slot x := refl _.
  Example missing (t : One) : Wrapped.pred t = option Wrapped := refl _.
  Fail Check Wrapped.literal {| slot := None; tag := One.pt; base := Wrapped.base tip |}.
  Fail Prod Inductive Negative := test : Negative → One.
  Prod Inductive Contra (X : Type) := test : X → One.
  Fail Prod Inductive Negative := base :> Contra Negative; tag : One.
End Fresh.
Import (coercions) Fresh.
Example imported_base : Fresh.Slot.slot Fresh.tip = None := refl _.

From HoTTM.Infra Require Import TrocqBridge.
Module CategoryTransfer.
  (* Field names belong to the child. Its two coercions still recover the
     original category and quiver used by the transfer graph. *)
  Prod Inductive Pointed :=
    category ( Obj; Arrow ::= Hom; id_at := identity; compose;
                left_unit; right_unit; assoc ) :> Category;
    point : Obj;
    loop : Arrow point point;
    fixed : loop = id_at point.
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

Module FreshAlternatives.
  Prod Inductive Steps : Nat → Type :=
    | none : Steps Nat.zero
    | more n : Nat; previous : Steps n; : Steps (Nat.succ n).
  Example recursive n (s : Steps n) :
    Steps.more.literal {| previous := s; n := n |} =
    Steps.more.pack (Nat.succ n) (n,(s,refl _)) := refl _.
  Print Structure Steps.more.
  Fail Derive Completions Steps.
  Fail Check Steps.pred.
  Print Assumptions recursive.
End FreshAlternatives.
