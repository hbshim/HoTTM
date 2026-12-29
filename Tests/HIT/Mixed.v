From HoTTM.Mathematics Require Import HigherCells.
Higher Inductive Shift (I : Type) (L : I → Type) (child : ∏ i : I, L i → I) : I → Type :=
  root : ∏ i : I, Shift I L child i;
  loop : ∏ (i : I) (l : L i), Shift I L child (child i l) → root i = root i.
Check Shift_rect_beta_loop.

Section Change.
  Context (I : Type) (L : I → Type) (child : ∏ i, L i → I).
  Local Notation F := (Shift I L child).
  Local Notation p := (root I L child).
  Local Notation t := (loop I L child).
  Context (P : ∏ i, F i → Type) (b : ∏ i, P i (p i))
    (d : ∏ i l x, P (child i l) x → Sig.lift (P i) (t i l x) (b i) (b i)).
  Higher Definition sweep : ∏ (i : I) (x : Shift I L child i), P i x :=
    loop => d; root => b.
  Definition start i : sweep i (p i) = b i := refl _.
  Definition action i l x : apd (sweep i) (t i l x) = d i l x (sweep (child i l) x) :=
    sweep_beta_loop i l x.
  Fail Definition same_fiber i l x : apd (sweep i) (t i l x) = d i l x (sweep i x) :=
    sweep_beta_loop i l x.
  Context (J : Type) (f : J → I) (k : ∏ j, L (f j) → J)
    (e : ∏ j l, f (k j l) = child (f j) l).
  Definition pulled j := F (f j).
  Definition argument j l (x : pulled (k j l)) := transport F (e j l) x.
  Definition along {a c : I} (r : a = c) (x : F a) : P a x → P c (transport F r x).
  Proof. revert x. elim r. intros i x v. exact v. Defined.
  Definition natural {a c : I} (r : a = c) (x : F a) :
    sweep c (transport F r x) = along r x (sweep a x).
  Proof. revert x. elim r. intros i x. exact (refl _). Defined.
  Definition substitute j l (x : pulled (k j l)) :
    apd (sweep (f j)) (t (f j) l (argument j l x)) =
      d (f j) l (argument j l x) (along (e j l) x (sweep (f (k j l)) x)) :=
    (action (f j) l (argument j l x) ·
      ap (d (f j) l (argument j l x)) (natural (e j l) x))%_eq.
End Change.
Print Assumptions substitute.

(** Two unrelated telescopes at one center. One changes color, one
    changes the index by a function of two dependent labels. *)
Higher Inductive Loom (I : Type) (f : I → I) (A : I → Type) (B : ∏ i : I, A i → Type)
  (g : ∏ (i : I) (a : A i), B i a → I) : I → Type :=
  seed : ∏ i : I, Loom I f A B g i;
  | jump : ∏ i : I, Loom I f A B g (f i) → seed i = seed i
  | thread : ∏ (j : I) (a : A j) (b : B j a), Loom I f A B g (g j a b) → seed j = seed j.
Section Patterns.
  Context (I : Type) (f : I → I) (A : I → Type) (B : ∏ i, A i → Type)
    (g : ∏ i a, B i a → I).
  Local Notation T := (Loom I f A B g).
  Local Notation z := (seed I f A B g).
  Local Notation u := (jump I f A B g).
  Local Notation v := (thread I f A B g).
  Context (P : ∏ i, T i → Type) (s : ∏ i, P i (z i))
    (d : ∏ i x, P (f i) x → Sig.lift (P i) (u i x) (s i) (s i))
    (e : ∏ i a b x, P (g i a b) x → Sig.lift (P i) (v i a b x) (s i) (s i)).
  Higher Definition weave : ∏ (i : I) (x : Loom I f A B g i), P i x :=
    thread => e; seed => s; jump => d.
  Definition first i x : apd (weave i) (u i x) = d i x (weave (f i) x) := weave_beta_jump i x.
  Definition second i a b x :
    apd (weave i) (v i a b x) = e i a b x (weave (g i a b) x) := weave_beta_thread i a b x.
  Fail Higher Definition missing : ∏ (i : I) (x : Loom I f A B g i), P i x :=
    seed => s; jump => d.
  Context (Y : Type) (y : I → Y)
    (l : ∏ i, T (f i) → Y → y i = y i)
    (r : ∏ i a b, T (g i a b) → Y → y i = y i).
  Higher Definition pattern : ∏ i : I, Loom I f A B g i → Y :=
    jump => l; seed => y; thread => r.
  Definition at_seed i : pattern i (z i) = y i := refl _.
  Definition chosen i a b x :
    ap (pattern i) (v i a b x) = r i a b x (pattern (g i a b) x) :=
    pattern_beta_thread i a b x.
End Patterns.
Print Assumptions first.
Print Assumptions second.
Print Assumptions chosen.
Fail Higher Inductive Nonpositive (I : Type) : I → Type :=
  nil : ∏ i : I, Nonpositive I i;
  twist : ∏ i : I, (Nonpositive I i → I) → Nonpositive I i → nil i = nil i.
Fail Higher Inductive Mismatch (I : Type) (f : I → I) : I → Type :=
  nil : ∏ i : I, Mismatch I f i;
  twist : ∏ i : I, Mismatch I f (f i) → nil i = nil (f i).
Fail Check Mismatch_HIT.nil.
