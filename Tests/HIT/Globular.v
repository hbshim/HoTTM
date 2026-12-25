(** The two top methods live over the same boundary. Neither specifies
    the other. The comparisons below retain the particular supplied data. *)
From HoTTM.Mathematics Require Import HigherCells.

Higher Inductive Chamber :=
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

Higher Inductive Galaxy (A : Type) :=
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
Fail Higher Inductive Skew :=
  z : Skew; p0 : z = z; p1 : z = z; u0 : p0 = p1; v0 : p1 = p0; t0 : u0 = v0.
Fail Higher Inductive Mixed :=
  z : Mixed; | edge : z = z | face : edge = edge.
Fail Higher Inductive WordBoundary :=
  z : WordBoundary; e : z = z; f : (e · e)%_eq = e; top : f = f.
