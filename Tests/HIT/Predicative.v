From HoTTM.Mathematics Require Import Language.
Section Tests.
  Universes u v.
  Constraint u < v.
  Context (P : Prop@{u}) (S T : Set@{u}) (x y : S) (X : Type@{u}).
  Definition lift : Set@{u} := P.
  Definition paths : Prop@{u} := x = y.
  Definition families : Set@{u} := X → S.
  Definition props : Set@{v} := Prop@{u}.
  Definition codes : Set@{v} := S = T.
  Definition pointwise : Prop@{u} := ∏ z : S, x = z.
  Definition same : HSet.carrier lift = HProp.carrier P := refl _.
  Definition path_type : HProp.carrier paths = (x = y) := refl _.
  Definition family_type : HSet.carrier families = (X → S) := refl _.
  Definition code_type : HSet.carrier codes = (S = T) := refl _.
  Fail Definition low : Set@{u} := Prop@{u}.
  Fail Definition bad : Prop@{u} := Two.
  Fail Definition arbitrary : Prop@{u} := X.
  Fail Definition any_set : Set@{u} := X.
  Fail Definition erased : Prop@{v} := S = T.
  Fail Definition discretized : Set@{v} := Set@{u}.
  Fail Definition arbitrary_product : Set@{u} := S → X.
End Tests.
Print Assumptions codes.
Print Assumptions families.
Print Assumptions props.
