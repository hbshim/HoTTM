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
Fail Definition strict_low@{h m | m < h} := @Family_rect_beta_tile@{h m h h h h h}.
Definition small_rec@{h m | m < h} (A : Type@{h}) (T : Type@{m}) :=
  @Family_rec_beta_tile@{h h h h h} A T.
Fail Definition strict_high_rec@{h m | h < m} := @Family_rec_beta_tile@{h m h h m}.
Definition lem_control (P : HProp) := Logic.lem P.
