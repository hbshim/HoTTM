(** Simultaneous relative attachment. Different labels may share either
    or both boundaries. Each has its own tip, seam and computation. *)
From HoTTM.Mathematics.CellAttachment Require Export UniformAction.

#[qualified] Higher Inductive Family (n : Nat) (X L : Type) (r : L → rim n X) :=
  | into : X → Family n X L r
  | tip : L → Family n X L r;
  seam : ∏ (l : L) (t : sphere n), into (outline n X (r l) t) = tip l.

Section Cells.
  Context (n : Nat) (X L : Type) (r : L → rim n X).
  Local Notation Y := (Family n X L r).
  Local Notation J := (@Family.into n X L r).
  Local Notation H := (@Family.seam n X L r).
  Local Notation z := (@Family.tip n X L r).
  Definition attached (l : L) : goal n X Y J (r l) := cap n X Y J (r l) (z l) (H l).
  Context (P : Y → Type) (f : ∏ x, P (J x)).
  Definition method (l : L) := display n X Y J (r l) P f (attached l).
  Context (w : ∏ l, method l).
  Definition point (l : L) := UniformAction.tip n J (r l) (H l) P f (w l).
  Definition strip (l : L) := UniformAction.belt n J (r l) (H l) P f (w l).
  Definition section : ∏ y, P y := @Family.rect n X L r P f point strip.
  Definition beta_cell (l : L) : act n X Y J (r l) P section (attached l) = w l.
  Proof.
    refine '(sound n X Y J (r l) (z l) (H l) P section · _)%_eq.
    exact (recover n J (r l) (H l) P f (w l) (λ t ↦ apd section (H l t))
      (@Family.rect_beta_seam n X L r P f point strip l)).
  Defined.
End Cells.
