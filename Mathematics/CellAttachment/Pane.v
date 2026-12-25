(** A signature has vertices V, incidences E, a family of arrows K,
    and a family of faces C with two arbitrary boundary functions.
    r records the change from the target index to the requested fiber. *)
From HoTTM Require Export Foundation.
From HoTTM.Mathematics.CellAttachment Require Export Words.
Definition after {I : Type} {a b : I} (s : a = b) {i : I} (r : b = i) : a = i :=
  @eq_dom_rect I b (λ i _ ↦ a = i) s i r.
Higher Inductive Panel (I V E : Type) (K C : E → Type) (lo hi : ∏ e : E, C e → K e)
  (idx : V → I) (src dst : E → V) (lbl : ∏ e : E, idx (src e) = idx (dst e)) (i : I) :=
  bud : ∏ v : V, (idx v = i) → Panel I V E K C lo hi idx src dst lbl i;
  lane : ∏ (e : E) (k : K e) (r : idx (dst e) = i),
    bud (src e) (after (lbl e) r) = bud (dst e) r;
  film : ∏ (e : E) (m : C e) (r : idx (dst e) = i), lane e (lo e m) r = lane e (hi e m) r.
