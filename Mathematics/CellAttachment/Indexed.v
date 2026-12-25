From HoTTM.Mathematics.CellAttachment Require Import Pane Compare Alignment.
From HoTTM.Mathematics.CellAttachment Require Import Disc.

Section Indexed.
  Context {I V E : Type} (K C : E → Type) (lo hi : ∏ e : E, C e → K e) (idx : V → I) (src dst : E → V)
    (lbl : ∏ e : E, idx (src e) = idx (dst e)).
  Definition G (i : I) := Panel I V E K C lo hi idx src dst lbl i.
  Definition mark {i : I} := @bud I V E K C lo hi idx src dst lbl i.
  Definition vertex (v : V) : G (idx v) := mark v (refl (idx v)).
  Definition line {i : I} := @lane I V E K C lo hi idx src dst lbl i.
  Definition layer {i : I} := @film I V E K C lo hi idx src dst lbl i.
  Definition shift (v : V) {i : I} (r : idx v = i) : transport G r (vertex v) = mark v r.
  Proof. elim r using eq_dom_rect. exact (refl _). Defined.
  Definition via (v : V) {i : I} (r : idx v = i) {z : G i} (t : mark v r = z) :
    transport G r (vertex v) = z := (shift v r · t)%_eq.
  Definition crossing (e : E) :=
    @via (src e) (idx (dst e)) (lbl e) (vertex (dst e)).
  Definition edge (e : E) (k : K e) : transport G (lbl e) (vertex (src e)) = vertex (dst e) :=
    crossing e (line e k (refl _)).
  Definition panel (e : E) (m : C e) : edge e (lo e m) = edge e (hi e m) :=
    ap (crossing e) (layer e m (refl _)).
  Section Dependent.
  Context (P : ∏ i, G i → Type).
  Definition carry (v : V) (b : P (idx v) (vertex v)) {i : I} (r : idx v = i) :
    P i (transport G r (vertex v)).
  Proof. elim r using eq_dom_rect. exact b. Defined.
  Definition marked (v : V) (b : P (idx v) (vertex v)) {i : I} (r : idx v = i) :
    P i (mark v r).
  Proof. elim r using eq_dom_rect. exact b. Defined.
  Definition method (v : V) (b : P (idx v) (vertex v)) {i : I}
    (r : idx v = i) {z : G i} (t : mark v r = z) (w : P i z) :
    Sig.lift (P i) (via v r t) (carry v b r) w ≃ Sig.lift (P i) t (marked v b r) w.
  Proof.
    revert z t w. elim r using eq_dom_rect. intros z t. elim t using eq_dom_rect.
    intro w. exact (id_equiv _).
  Defined.
  Definition action (f : ∏ i (z : G i), P i z) (v : V) {i : I}
    (r : idx v = i) {z : G i} (u : transport G r (vertex v) = z) :
    Sig.lift (P i) u (carry v (f (idx v) (vertex v)) r) (f i z).
  Proof.
    revert z u. elim r using eq_dom_rect. intros z u. exact (apd (f (idx v)) u).
  Defined.


  Context (b : ∏ v, P (idx v) (vertex v)).
  Definition Raw (e : E) := over (P (idx (dst e)))
    (carry (src e) (b (src e)) (lbl e)) (b (dst e)).
  Definition LocalSide (e : E) := over (P (idx (dst e)))
    (marked (src e) (b (src e)) (lbl e)) (b (dst e)).
  Definition view (e : E) (t : mark (src e) (lbl e) = vertex (dst e)) :
    Raw e (crossing e t) ≃ LocalSide e t :=
    method (src e) (b (src e)) (lbl e) t (b (dst e)).

  Context (p : ∏ e (k : K e), Raw e (edge e k))
    (w : ∏ e (m : C e), Sig.lift (Raw e) (panel e m) (p e (lo e m)) (p e (hi e m))).
  Definition line_lane (e : E) (k : K e) {i : I} (r : idx (dst e) = i) :
    Sig.lift (P i) (line e k r)
      (marked (src e) (b (src e)) (after (lbl e) r)) (marked (dst e) (b (dst e)) r).
  Proof. elim r using eq_dom_rect. exact (view e _ (p e k)). Defined.

  Definition cell_map (e : E) (m : C e) :=
    change (crossing e) (Raw e) (LocalSide e) (view e) (layer e m (refl _)) (p e (lo e m)) (p e (hi e m)).
  Definition line_film (e : E) (m : C e) {i : I} (r : idx (dst e) = i) :
    cell (P i) (layer e m r) (line_lane e (lo e m) r) (line_lane e (hi e m) r).
  Proof. elim r using eq_dom_rect. exact (cell_map e m (w e m)). Defined.
  Definition panel_rect (i : I) :=
    @Panel_rect I V E K C lo hi idx src dst lbl i (P i)
      (λ v ↦ @marked v (b v) i) (λ e k ↦ @line_lane e k i)
      (λ e m ↦ @line_film e m i).
  Definition beta_vertex (v : V) : panel_rect (idx v) (vertex v) = b v := refl _.

  Definition readback (v : V) {i : I} (r : idx v = i) {z : G i} (t : mark v r = z) :
    method v (b v) r t (panel_rect i z) (action panel_rect v r (via v r t)) =
    apd (panel_rect i) t.
  Proof.
    revert z t. elim r using eq_dom_rect. intros z t. elim t using eq_dom_rect.
    exact (refl _).
  Defined.
  Definition meas (e : E) (u : transport G (lbl e) (vertex (src e)) = vertex (dst e)) :
    Raw e u := action panel_rect (src e) (lbl e) u.
  Definition native (e : E) (t : mark (src e) (lbl e) = vertex (dst e)) :
    LocalSide e t := apd (panel_rect (idx (dst e))) t.
  Definition check (e : E) (t : mark (src e) (lbl e) = vertex (dst e)) :
    view e t (meas e (crossing e t)) = native e t := readback (src e) (lbl e) t.

  Definition local_lane (e : E) (k : K e) : native e (line e k (refl _)) = view e _ (p e k) :=
    @Panel_rect_beta_lane I V E K C lo hi idx src dst lbl (idx (dst e)) (P (idx (dst e)))
      (λ v ↦ @marked v (b v) (idx (dst e)))
      (λ x t ↦ @line_lane x t (idx (dst e)))
      (λ x m ↦ @line_film x m (idx (dst e))) e k (refl _).
  Definition beta_lane (e : E) (k : K e) : meas e (edge e k) = p e k :=
    read_edge (crossing e) (Raw e) (LocalSide e) (view e) (meas e) (native e) (check e)
      (x := line e k (refl _)) (b := p e k) (local_lane e k).
  Definition image (e : E) (m : C e) : Sig.lift (Raw e) (panel e m) (p e (lo e m)) (p e (hi e m)) :=
    move (Sig.lift (Raw e) (panel e m)) (beta_lane e (lo e m)) (beta_lane e (hi e m)) (apd (meas e) (panel e m)).
  Definition beta_panel (e : E) (m : C e) : image e m = w e m.
  Proof.
    apply (equiv_injective (cell_map e m)).
    refine '(@natural _ _ (crossing e) (Raw e) (LocalSide e) (view e)
      (meas e) (native e) (check e) _ _ (layer e m (refl _))
      (p e (lo e m)) (p e (hi e m)) (local_lane e (lo e m)) (local_lane e (hi e m)) · _)%_eq.
    exact (@Panel_rect_beta_film I V E K C lo hi idx src dst lbl (idx (dst e)) (P (idx (dst e)))
      (λ v ↦ @marked v (b v) (idx (dst e)))
      (λ x t ↦ @line_lane x t (idx (dst e)))
      (λ x k ↦ @line_film x k (idx (dst e))) e m (refl _)).
  Defined.
  End Dependent.

  (** A constant target still has a change of index at the source.
      Contract that change before lowering a lift to an ordinary path. *)
  Section Ordinary.
    Context (Y : Type) (f : V → Y).
    Local Notation T := (λ i (_ : G i) ↦ Y).
    Definition plain (v : V) {i : I} (r : idx v = i) {z : G i}
      (a : transport G r (vertex v) = z) (y : Y) :
      (f v = y) ≃ Sig.lift (T i) a (carry T v (f v) r) y.
    Proof.
      revert z a. elim r using eq_dom_rect. intros z a.
      elim a using eq_dom_rect. exact (id_equiv _).
    Defined.
    Local Notation R := (Raw T f).
    Definition expose e a := plain (src e) (lbl e) (z:=vertex (dst e)) a (f (dst e)).
    Context (l : ∏ e, K e → f (src e) = f (dst e))
      (s : ∏ e m, l e (lo e m) = l e (hi e m)).
    Definition lifted e k := expose e (edge e k) (l e k).
    Definition lifted_face e m :=
      constant_change (R e) (expose e) (panel e m) (l e (lo e m)) (l e (hi e m)) (s e m).
    Definition panel_rec := panel_rect T f lifted lifted_face.
    Local Notation measured := (meas T f lifted lifted_face).
    Definition value e a := Equiv.inverse (expose e a) (measured e a).
    Definition agrees e a := Equiv.counit (expose e a) (measured e a).
    Definition rec_lane e k : value e (edge e k) = l e k :=
      constant_read (R e) (expose e) (value e) (measured e) (agrees e)
        (u:=l e k) (beta_lane T f lifted lifted_face e k).
    Definition rec_panel e m :
      move (@eq _) (rec_lane e (lo e m)) (rec_lane e (hi e m)) (ap (value e) (panel e m)) = s e m.
    Proof.
      apply (equiv_injective (constant_change (R e) (expose e)
        (panel e m) (l e (lo e m)) (l e (hi e m)))).
      refine '(constant_descend (R e) (expose e) (value e) (measured e) (agrees e)
        (u:=l e (lo e m)) (v:=l e (hi e m))
        (beta_lane T f lifted lifted_face e (lo e m))
        (beta_lane T f lifted lifted_face e (hi e m)) (panel e m) · _)%_eq.
      exact (beta_panel T f lifted lifted_face e m).
    Defined.
  End Ordinary.
End Indexed.
