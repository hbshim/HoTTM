(** Step through this file with C-c C-n in Proof General. *)
From HoTTM.Mathematics Require Import HigherCells.

Higher Inductive Family (A : Type) :=
  pts : A → Family A;
  u : ∏ a : A, pts a = pts a;
  v : ∏ a : A, pts a = pts a;
  tile : ∏ a : A, u a = v a.

Section Examples.
  Context (A : Type).
  Definition origin (_ : A) := Circle.base.
  Definition around (_ : A) := Circle.loop.
  Definition same (a : A) := refl (around a).
  Higher Definition wind : Family A → Circle :=
    pts => origin; u => around; v => around; tile => same.

  Definition point (a : A) : wind (pts A a) = Circle.base := refl _.
  Definition twice (a : A) :
    ap wind (u A a · v A a)%_eq = (Circle.loop · Circle.loop)%_eq.
  Proof.
    rewrite (ap_concat wind (u A a) (v A a)).
    rewrite (wind_beta_u a).
    rewrite (wind_beta_v a).
    exact (refl _).
  Defined.
  Definition read_tile (a : A) :
    corrected wind (tile A a) (wind_beta_u a) (wind_beta_v a) = refl Circle.loop :=
    wind_beta_tile a.

  Context (P : Family A → Type) (b : ∏ a, P (pts A a))
    (l : ∏ a, Sig.lift P (u A a) (b a) (b a))
    (r : ∏ a, Sig.lift P (v A a) (b a) (b a))
    (w : ∏ a, cell P (tile A a) (l a) (r a)).
  Higher Definition section : ∏ z : Family A, P z :=
    tile => w; v => r; pts => b; u => l.
  Definition at_point (a : A) : section (pts A a) = b a := refl _.
  Definition recover (a : A) :
    section_image_tile a = w a :=
    section_beta_tile a.
End Examples.

(* The two routes run in opposite directions. Fail should succeed. *)
Fail Higher Inductive Broken :=
  | source : Broken | target : Broken;
  go : source = target; return_route : target = source;
  wrong : go = return_route.

(* A route and a detour with endpoints that vary with the label. *)
Higher Inductive Detour (A : Type) (f : A → A) :=
  stop : A → Detour A f;
  onward : ∏ a : A, stop a = stop (f a);
  back : ∏ a : A, stop (f (f a)) = stop a;
  agreement : ∏ a : A, (onward a · onward (f a))%_eq = (back a)⁻¹%_eq.
Check Detour_rect_beta_agreement.
Print Assumptions recover.

(* Name two parallel homotopies of a loop, then identify them. *)
Higher Inductive Seal :=
  mark : Seal;
  line : mark = mark;
  | near : line = line | far : line = line;
  filling : near = far.
Section SealMaps.
  Context (Y : Type) (y : Y) (p : y = y) (q r : p = p) (h : q = r).
  Higher Definition send : Seal → Y :=
    mark => y; line => p; near => q; far => r; filling => h.
  Definition recovered : send_image_filling = h := send_beta_filling.
  Fail Higher Definition incomplete : Seal → Y :=
    mark => y; line => p; near => q; far => r.
End SealMaps.

(* A method can use the value of the section at its input. *)
Higher Inductive Wheel :=
  centre : Wheel;
  turn : Wheel → centre = centre.
Section WheelSections.
  Context (P : Wheel → Type) (b : P centre)
    (d : ∏ x, P x → Sig.lift P (turn x) b b).
  Higher Definition read : ∏ x : Wheel, P x :=
    centre => b; turn => d.
  Definition at_input x : apd read (turn x) = d x (read x) := read_beta_turn x.
End WheelSections.

(* A lane joins two vertices across a specified path of indices. *)
Higher Inductive Corridor (I : Type) (s t : I) (r : s = t) : I → Type :=
  endpt : ∏ i : I, Corridor I s t r i;
  lane : ∏ e : One, Nat → transport (Corridor I s t r) r (endpt s) = endpt t;
  join : ∏ (e : One) (k : Nat), lane e k = lane e (Nat.succ k).
Section Corridors.
  Context (I : Type) (s t : I) (r : s = t) (Y : Type) (f : I → Y)
    (p : One → Nat → f s = f t) (d : ∏ e k, p e k = p e (Nat.succ k)).
  Higher Definition travel : ∏ i : I, Corridor I s t r i → Y :=
    endpt => f; lane => p; join => d.
  Definition route e k : travel_image_join e k = d e k := travel_beta_join e k.
End Corridors.
Print Assumptions recovered.
Print Assumptions at_input.
Print Assumptions route.
