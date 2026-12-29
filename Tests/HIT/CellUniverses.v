From HoTTM.Mathematics Require Import HigherCells.
From HoTTM.HITTests Require Import Walkthrough.
Set Printing Universes.
About Family.
About Family_rec.
About Family_rect.
About Family_rec_beta_tile.
About Family_rect_beta_tile.
Unset Printing Universes.
Definition high@{h m | h < m} := @Family_rect_beta_tile@{h m m h h m m}.
Definition low@{h m | m < h} := @Family_rect@{h m h h h h h}.
Definition low_law@{h m | m < h} (A : Type@{h}) (P : Family@{h h h} A → Type@{m}) :=
  @Family_rect_beta_tile@{h h h h h h h} A P.
Definition strict_low@{h m | m < h} := @Family_rect_beta_tile@{h m h h h h h}.
Definition small_rec@{h m | m < h} (A : Type@{h}) (T : Type@{m}) :=
  @Family_rec_beta_tile@{h h h h h} A T.
Definition strict_high_rec@{h m | h < m} := @Family_rec_beta_tile@{h m h h m}.
Definition lem_control (P : HProp) := Logic.lem P.


(** All four clients use the same instance of the carrier and of tile.
    Only the targets and the universes used to compare their actions vary. *)
Section Fixed.
  Universes l h k.
  Constraint l < h, h < k.
  Context (A : Type@{h}).
  Local Notation X := (Family@{h h h} A).
  Local Notation pt := (pts@{h h h} A).
  Local Notation first := (u@{h h h} A).
  Local Notation second := (v@{h h h} A).
  Local Notation face := (tile@{h h} A).

  Section Small.
    Context (P : X → Type@{l}) (f : ∏ a, P (pt a))
      (p : ∏ a, Sig.lift P (first a) (f a) (f a))
      (q : ∏ a, Sig.lift P (second a) (f a) (f a))
      (w : ∏ a, cell P (face a) (p a) (q a)).
    Definition small_section : ∏ x : X, P x :=
      @Family_rect@{h l h h h h h} A P f p q w.
    Definition small_start a : small_section (pt a) = f a := refl _.
    Definition small_edge a : apd small_section (first a) = p a :=
      @Family_rect_beta_u@{h l h h h h h} A P f p q w a.
    Definition small_end a : apd small_section (second a) = q a :=
      @Family_rect_beta_v@{h l h h h h h} A P f p q w a.
    Definition small_surface a :
      adjusted small_section (face a) (small_edge a) (small_end a) = w a :=
      @Family_rect_beta_tile@{h l h h h h h} A P f p q w a.
  End Small.

  Section SmallMap.
    Context (T : Type@{l}) (f : A → T) (p q : ∏ a, f a = f a) (w : ∏ a, p a = q a).
    Definition small_map : X → T := @Family_rec@{h h h h h} A T f p q w.
    Definition small_value a : small_map (pt a) = f a := refl _.
    Definition small_line a : ap small_map (first a) = p a :=
      @Family_rec_beta_u@{h h h h h} A T f p q w a.
    Definition small_other a : ap small_map (second a) = q a :=
      @Family_rec_beta_v@{h h h h h} A T f p q w a.
    Definition small_tile a :
      corrected small_map (face a) (small_line a) (small_other a) = w a :=
      @Family_rec_beta_tile@{h h h h h} A T f p q w a.
  End SmallMap.

  Section Large.
    Context (P : X → Type@{k}) (f : ∏ a, P (pt a))
      (p : ∏ a, Sig.lift P (first a) (f a) (f a))
      (q : ∏ a, Sig.lift P (second a) (f a) (f a))
      (w : ∏ a, cell P (face a) (p a) (q a)).
    Definition large_section : ∏ x : X, P x :=
      @Family_rect@{h k k h h k k} A P f p q w.
    Definition large_start a : large_section (pt a) = f a := refl _.
    Definition large_edge a : apd large_section (first a) = p a :=
      @Family_rect_beta_u@{h k k h h k k} A P f p q w a.
    Definition large_end a : apd large_section (second a) = q a :=
      @Family_rect_beta_v@{h k k h h k k} A P f p q w a.
    Definition large_surface a :
      adjusted large_section (face a) (large_edge a) (large_end a) = w a :=
      @Family_rect_beta_tile@{h k k h h k k} A P f p q w a.
  End Large.

  Section LargeMap.
    Context (T : Type@{k}) (f : A → T) (p q : ∏ a, f a = f a) (w : ∏ a, p a = q a).
    Definition large_map : X → T := @Family_rec@{h k h h k} A T f p q w.
    Definition large_value a : large_map (pt a) = f a := refl _.
    Definition large_line a : ap large_map (first a) = p a :=
      @Family_rec_beta_u@{h k h h k} A T f p q w a.
    Definition large_other a : ap large_map (second a) = q a :=
      @Family_rec_beta_v@{h k h h k} A T f p q w a.
    Definition large_tile a :
      corrected large_map (face a) (large_line a) (large_other a) = w a :=
      @Family_rec_beta_tile@{h k h h k} A T f p q w a.
  End LargeMap.
End Fixed.
Set Printing Universes.
About small_surface.
About large_surface.
About small_tile.
About large_tile.
Unset Printing Universes.
Print Assumptions small_surface.
Print Assumptions large_tile.
