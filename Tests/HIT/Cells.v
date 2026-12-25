(** Conversion under a dependent telescope and transaction boundaries. *)
From HoTTM.Mathematics Require Import HigherCells.

Definition keep {A : Type} (x : A) := x.
Higher Inductive Grouped (A : Type) (B : A → Type) :=
  elem : ∏ (a : A) (b : B a), Grouped A B;
  strand : ∏ (a : A) (b : B a), elem a b = elem a (keep b);
  cycle : ∏ (a : A) (b : B a), elem a b = elem a b;
  across : ∏ (a : A) (b : B a), (strand a b · cycle a b)%_eq = cycle a (keep b).
Fail Higher Inductive Mismatch (A : Type) (B : A → Type) :=
  mark : ∏ (a : A) (b : B a), Mismatch A B;
  edge : ∏ (a : A) (b : B a), mark a b = mark a (keep b);
  square : ∏ (a : A) (b c : B a), (edge a b · edge a c)%_eq = edge a b.
Fail Check Mismatch_HIT.Mismatch.
Fail Higher Inductive Clash :=
  Clash_rec : Clash; line : Clash_rec = Clash_rec; square : line = line.
Fail Higher Inductive Reserved (sf__P : Type) :=
  pt : Reserved sf__P; p : pt = pt; u : p = p.
Fail Higher Inductive Capture (A : Type) :=
  elem0 : A → Capture A; cycle0 : ∏ A : A, elem0 A = elem0 A.
Fail Check Capture.

(* The functor argument occurs in a constructor binder. Its short name
   is unavailable to the user of the instantiated presentation. *)
Module Type Data.
  Definition T := Circle.
End Data.
Module Make (D : Data).
  Higher Inductive Plate :=
    mark : D.T → Plate;
    line : ∏ a : D.T, mark a = mark a;
    face : ∏ a : D.T, line a = line a.
End Make.
Module Concrete.
  Definition T := Circle.
End Concrete.
Module Copy := Make Concrete.
Module Alias := Copy.
Module Shadow.
  Definition T := One.
  Definition Plate := One.
  Definition mark := One.pt.
  Definition point (x : Circle) := x.
  Definition stationary (x : Circle) := refl x.
  Definition stable (x : Circle) := refl (stationary x).
  Fail Higher Definition read : Alias.Plate_HIT.Plate → Circle :=
    mark => point; line => stationary.
  Fail Check read.
  Fail Higher Definition read : Alias.Plate_HIT.Plate → Circle :=
    mark => point; line => stationary; face => stationary.
  Fail Check read_beta_mark.
  Higher Definition read : Alias.Plate_HIT.Plate → Circle :=
    face => stable; line => stationary; mark => point.
  Definition use (x : Circle) : read (Copy.Plate_HIT.mark x) = x := refl _.
  Definition actual (x : Circle) : read_image_face x = stable x := read_beta_face x.
  Definition taken_beta_face := One.pt.
  Fail Higher Definition taken : Copy.Plate_HIT.Plate → Circle :=
    face => stable; line => stationary; mark => point.
  Fail Check taken.
End Shadow.

(* A graph in flat spelling uses exactly the original graph recursor. *)
Higher Inductive LoopGraph := dot : LoopGraph; turn : dot = dot.
Higher Definition spin : LoopGraph → Circle := dot => Circle.base; turn => Circle.loop.
Definition old_rec : spin = LoopGraph_rec Circle Circle.base Circle.loop := refl _.
Print Assumptions Shadow.actual.
