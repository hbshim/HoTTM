From HoTTM.Mathematics Require Import Language.
Structure Need (A : Type) (x y : A) := given : x = y.
Check Need.given.
Inductive Lights := | red : Lights | blue : Lights.
Check Lights_rect.
Inductive Stretch (A : Type) := | east : Stretch A | west : Stretch A; line : A → east = west.
Check Stretch_rec_beta_line.
CoInductive Stream (A : Type) := tick : A → Stream A → Stream A.
Section Tests.
 Universes u v.
 Constraint u < v.
 Context (P : Prop@{u}) (S : Set@{u}).
 Check P.
 Check S.
End Tests.
Inductive Empty := .
Definition from_empty (A : Type) (x : Empty) : A := Empty_rec A x.
Inductive Single := one : Single.
Higher Definition wrap : Single → One := one => One.pt.
Example nullary : wrap one = One.pt := refl _.

(** The structure supplies its equality. The bridge generates one. *)
Definition make_need (A : Type) (x y : A) (p : x = y) : Need A x y :=
  @Need.literal A x y {| given := p |}.
Definition supplied (A : Type) (x y : A) (p : x = y) :
  Need.given (make_need A x y p) = p := refl _.
Section Generated.
  Context (A Y : Type) (u v : Y) (h : A → u = v).
  Higher Definition cross : Stretch A → Y := east => u; west => v; line => h.
  Definition point : cross (@east A) = u := refl _.
  Definition action a : ap cross (@line A a) = h a := cross_beta_line a.
End Generated.

Inductive? Preview := south : Preview; wind : south = south.
Fail Check Preview.
Module Again.
  Import Language.
  Structure Item := raw : Type.
  Definition code := @Item.literal {| raw := Two |}.
  Example projection : Item.raw code = Two := refl _.
End Again.
