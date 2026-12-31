(** The two top methods live over the same boundary. Neither specifies
    the other. The comparisons below retain the particular supplied data. *)
From HoTTM.Mathematics Require Import HigherCells.

Inductive Chamber :=
  | x : Chamber | y : Chamber;
  | p : x = y | q : x = y;
  | a : p = q | b : p = q;
  | front : a = b | rear : a = b.

Section Rooms.
  Context (P : Chamber → Type) (u : P x) (v : P y)
    (l : Sig.lift P p u v) (r : Sig.lift P q u v)
    (i : cell P a l r) (j : cell P b l r).
  Local Notation D := (λ t : p = q ↦ cell P t l r).
  Context (h : Sig.lift D front i j) (k : Sig.lift D rear i j).
  Higher Definition inside : ∏ z : Chamber, P z :=
    rear => k; p => l; a => i; front => h; x => u; b => j; q => r; y => v.
  Definition start : inside x = u := refl _.
  Definition first : inside_image_front = h := inside_beta_front.
  Definition second : inside_image_rear = k := inside_beta_rear.
  Fail Higher Definition swapped : ∏ z : Chamber, P z :=
    x => u; y => v; p => l; q => r; a => i; b => j; front => k; rear => h.
End Rooms.
Print Assumptions first.
Print Assumptions second.

Inductive Galaxy (A : Type) :=
  site : A → Galaxy A;
  ray : ∏ i : A, site i = site i;
  | side : ∏ i : A, ray i = ray i
  | back : ∏ i : A, ray i = ray i;
  | left : ∏ i : A, side i = back i
  | right : ∏ i : A, side i = back i;
  summit : ∏ i : A, left i = right i.
Section Maps.
  Context (A Y : Type) (f : A → Y) (g : ∏ i, f i = f i)
    (s t : ∏ i, g i = g i) (l r : ∏ i, s i = t i) (w : ∏ i, l i = r i).
  Higher Definition view : Galaxy A → Y :=
    site => f; ray => g; side => s; back => t; left => l; right => r; summit => w.
  Definition at_site i : view (site A i) = f i := refl _.
  Definition read_top i : view_image_summit i = w i := view_beta_summit i.
End Maps.
Print Assumptions Galaxy_rect_beta_summit.
Print Assumptions read_top.
Fail Inductive Skew :=
  z : Skew; p0 : z = z; p1 : z = z; u0 : p0 = p1; v0 : p1 = p0; t0 : u0 = v0.
Fail Inductive Mixed :=
  z : Mixed; | edge : z = z | face : edge = edge.
Inductive WordBoundary :=
  z : WordBoundary; e : z = z; f : (e · e)%_eq = e; top : f = f.

(** These fixed instances separate the size of a target that can be
    lifted by cumulativity from a genuinely larger target. Increasing the
    whole instance also changes the source of the displayed family. *)
Section FixedTowers.
  Universes l h k n.
  Constraint l < h, h < k, k < n.
  Local Notation C := Chamber@{h k h k h h h}.
  Context (P : C → Type@{l}) (Q : C → Type@{k}).
  Definition small_section := @Chamber_rect@{h k h k h h h} P.
  Definition small_front := @Chamber_rect_beta_front@{h k h k h h h} P.
  Fail Definition too_large := @Chamber_rect@{h k h k h h h} Q.
  Fail Definition raised := @Chamber_rect@{k n k n k k k} Q.
  Context (A : Type@{h}) (T : Type@{l}) (U : Type@{k}).
  Local Notation G := (Galaxy@{h k h k} A).
  Context (f : A → T) (g : ∏ i, f i = f i)
    (s t : ∏ i, g i = g i) (a b : ∏ i, s i = t i) (w : ∏ i, a i = b i).
  Definition small_map : G → T := @Galaxy_rec@{h k h k} A T f g s t a b w.
  Example small_site i : small_map (site@{h k h k} A i) = f i := refl _.
  Definition small_top i := @Galaxy_rec_beta_summit@{h k h k} A T f g s t a b w i.
  Fail Definition large_map := @Galaxy_rec@{h k h k} A U.
  Fail Definition large_section (R : G → Type@{k}) := @Galaxy_rect@{k n k n} A R.
End FixedTowers.
Print Assumptions small_top.
