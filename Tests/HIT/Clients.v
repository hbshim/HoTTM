(** Fresh library imports must retain the constructor metadata and names. *)
From HoTTM.Mathematics Require Import HigherCells.
From HoTTM.HITTests Require Globular Recursive Indexed Polynomial.

Module ChamberClient.
  Import Globular.
  Section Values.
    Context (Y : Type) (u v : Y) (l r : u = v) (s t : l = r) (h k : s = t).
    Higher Definition send : Chamber → Y :=
      x => u; y => v; p => l; q => r; a => s; b => t; front => h; rear => k.
    Definition point : send x = u := refl _.
    Definition edge : ap send p = l := send_beta_p.
    Definition face : corrected send a send_beta_p send_beta_q = s := send_beta_a.
    Definition first_method : send_image_front = h := send_beta_front.
    Definition other_method : send_image_rear = k := send_beta_rear.
  End Values.
End ChamberClient.

Module RecursiveClient.
  Import Recursive.
  Section Values.
    Context (Y : Type) (u : Y) (d : Coil → Y → u = u).
    Higher Definition run : Coil → Y := hub => u; lap => d.
    Definition computes x : ap run (lap x) = d x (run x) := run_beta_lap x.
    Fail Higher Definition missing : Coil → Y := hub => u.
    Fail Check missing_beta_hub.
  End Values.
End RecursiveClient.

Module Independent.
  Higher Inductive? Twig := sprout : Twig.
  Fail Check Twig.
  Higher Inductive Twig := | sprout : Twig.
  Higher Definition choose : Twig → One := sprout => One.pt.
  Example singleton : choose sprout = One.pt := refl _.
  Higher Inductive Spur (A : Type) (B : A → Type) :=
    centre : ∏ (a : A) (b : B a), Spur A B;
    | clockwise : ∏ (a : A) (b : B a), centre a b = centre a b
    | reverse : ∏ (a : A) (b : B a), centre a b = centre a b;
    face : ∏ (a : A) (b : B a), clockwise a b = reverse a b;
    seal : ∏ (a : A) (b : B a), face a b = face a b.
  Print Assumptions Spur_rect_beta_seal.
End Independent.

Module IndexedClient.
  Import Indexed.
  Section Values.
    Context (I : Type) (Y : Type) (f : I → Y)
      (g : ∏ i : I, Nat → f i = f i) (h : ∏ i n, g i n = g i (Nat.succ n)).
    Higher Definition read : ∏ i : I, Plain I i → Y := origin => f; way => g; step => h.
    Example changed i n : read_image_step i n = h i n := read_beta_step i n.
  End Values.
End IndexedClient.
Print Assumptions ChamberClient.first_method.
Print Assumptions RecursiveClient.computes.
Print Assumptions IndexedClient.changed.
