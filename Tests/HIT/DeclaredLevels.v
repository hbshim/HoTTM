From HoTTM.Mathematics Require Import Language.
Structure Span@{u v} (X : Type@{u}) (Y : X → Type@{v}) := point : X; fiber : Y point.
Set Printing Universes.
About Span.
About Span.point.
About Span.fiber.
About Span.point_pred.
About Span.pred.
About Span.Span_rect.
Unset Printing Universes.
Section Fields.
  Universes i j.
  Context (A : Type@{i}) (B : A → Type@{j}) (a : A) (b : B a).
  Definition input : Span@{i j} A B :=
    @Span.literal@{i j} A B {| point := a; fiber := b |}.
  Definition base : Span.point@{i j} input = a := refl _.
  Definition displayed : Span.fiber@{i j} input = b := refl _.
  Definition last : Span.pred@{i j} A B a = B a := refl _.
  Definition first : Span.point_pred@{i j} A B a = B a := refl _.
End Fields.
Definition low@{i j | j < i} := @displayed@{i j}.
Definition high@{i j | i < j} := @displayed@{i j}.
Inductive Bridge@{u h} (X : Type@{u}) : Type@{h} :=
  | east : Bridge X | west : Bridge X;
  line : X → east = west.
Set Printing Universes.
About Bridge.
About Bridge_rect.
About Bridge_rect_beta_line.
Unset Printing Universes.
Section Fixed.
  Universes i m h n.
  Constraint i <= h, m < h, h < n.
  Context (X : Type@{i}).
  Local Notation B := (Bridge@{i h} X).
  Local Notation a := (@east@{i h} X).
  Local Notation b := (@west@{i h} X).
  Local Notation p := (@line@{i h} X).
  Section Smaller.
    Context (P : B → Type@{m}) (u : P a) (v : P b) (w : ∏ x, Sig.lift P (p x) u v).
    Definition small := @Bridge_rect@{i h m h} X P u v w.
    Definition small_first : small a = u := refl _.
    Definition small_edge x : apd small (p x) = w x :=
      @Bridge_rect_beta_line@{i h h m} X P u v w x.
  End Smaller.
  Section Larger.
    Context (P : B → Type@{n}) (u : P a) (v : P b) (w : ∏ x, Sig.lift P (p x) u v).
    Definition large := @Bridge_rect@{i h n n} X P u v w.
    Definition large_last : large b = v := refl _.
    Definition large_edge x : apd large (p x) = w x :=
      @Bridge_rect_beta_line@{i h n n} X P u v w x.
  End Larger.
End Fixed.
Print Assumptions small_edge.
Print Assumptions large_edge.
Fail Definition impossible@{h i | h < i} (A : Type@{i}) := Bridge@{i h} A.
Fail Inductive Wrong@{u} (A : Type@{u}) : Type@{h} :=
  x : Wrong A; y : A → x = x.
Fail Check Wrong.
