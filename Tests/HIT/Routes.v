From HoTTM.Mathematics Require Import HigherCells.
Higher Inductive Routes (I V K : Type) (i : V → I) (a b : V)
    (r s : i a = i b) (e : r = s) : I → Type :=
  z : ∏ v : V, Routes I V K i a b r s e (i v);
  | first : ∏ k : K, transport (Routes I V K i a b r s e) r (z a) = z b
  | second : ∏ k : K, transport (Routes I V K i a b r s e) s (z a) = z b;
  film : ∏ k : K,
    transport (edge_over (Routes I V K i a b r s e) (z a) (z b)) e (first k) = second k.

Section Comparison.
  Context (I V K : Type) (i : V → I) (a b : V) (r s : i a = i b) (e : r = s).
  Local Notation F := (Routes I V K i a b r s e).
  Local Notation pt := (z I V K i a b r s e).
  Local Notation l := (first I V K i a b r s e).
  Local Notation t := (second I V K i a b r s e).
  Local Notation φ := (film I V K i a b r s e).
  Local Notation E := (edge_over F (pt a) (pt b)).
  Context (P : ∏ j, F j → Type) (u : ∏ v, P (i v) (pt v)).
  Local Notation D := (Routes_HIT.first_lift I V K i a b r s e P u).
  Context (d : ∏ k, D r (l k)) (g : ∏ k, D s (t k))
    (w : ∏ k, Sig.lift (D s) (φ k) (reindex D e (d k)) (g k)).
  Higher Definition read : ∏ (j : I) (x : Routes I V K i a b r s e j), P j x :=
    first => d; film => w; z => u; second => g.
  Definition value v : read (i v) (pt v) = u v := refl _.
  Definition chosen k : read_image_film k = w k := read_beta_film k.
  Fail Definition wrong k : E s := l k.
  Fail Higher Definition misplaced : ∏ (j : I) (x : Routes I V K i a b r s e j), P j x :=
    first => g; second => d; z => u; film => w.
  Fail Higher Definition incomplete : ∏ (j : I) (x : Routes I V K i a b r s e j), P j x :=
    first => d; second => g; z => u.
  Context (Y : Type) (f : V → Y) (p q : K → f a = f b) (h : ∏ k, p k = q k).
  Higher Definition send : ∏ j : I, Routes I V K i a b r s e j → Y :=
    z => f; first => p; second => q; film => h.
  Definition ordinary k : send_image_film k = h k := send_beta_film k.

  Section Change.
    Context (J : Type) (σ : J → I) (x y : J) (ax : σ x = i a) (yb : σ y = i b).
    Definition map (p : x = y) : i a = i b := (ax⁻¹ · ap σ p · yb)%_eq.
    Context (p' q' : x = y) (h' : p' = q') (c : map p' = r).
    Definition pulled := λ j ↦ F (σ j).
    Definition line := edge_over pulled (transport F ax⁻¹%_eq (pt a)) (transport F yb⁻¹%_eq (pt b)).
    Definition change (v : x = y) : line v ≃ E (map v) :=
      Routes.change_base F σ ax yb (pt a) (pt b) v.
    Definition new_first k : line p' := Routes.leg map E line change c (l k).
    Definition new_second k : line q' :=
      Routes.leg map E line change (Routes.comparison map h' c e) (t k).
    Definition new_face k : transport line h' (new_first k) = new_second k :=
      Routes.face map E line change h' c e (φ k).
    Definition R := Routes.pulled map E line change D.
    Definition new_method k (v : Sig.lift (D s) (φ k) (reindex D e (d k)) (g k)) :
      Sig.lift (R q') (new_face k)
        (reindex R h' (Routes.method map E line change D c (d k)))
        (Routes.method map E line change D (Routes.comparison map h' c e) (g k)) :=
      Routes.displayed map E line change D h' c e (φ k) (u:=d k) v.
    Definition after_substitution k : new_method k (read_image_film k) = new_method k (w k) :=
      ap (new_method k) (chosen k).
  End Change.
End Comparison.
Print Assumptions after_substitution.
Print Assumptions ordinary.

Fail Higher Inductive Reversed (I V : Type) (i : V → I) (a b : V)
    (r s : i a = i b) (e : s = r) : I → Type :=
  v : ∏ x : V, Reversed I V i a b r s e (i x);
  | l : ∏ k : One, transport (Reversed I V i a b r s e) r (v a) = v b
  | t : ∏ k : One, transport (Reversed I V i a b r s e) s (v a) = v b;
  c : ∏ k : One, transport (edge_over (Reversed I V i a b r s e) (v a) (v b)) e (l k) = t k.
Fail Check Reversed_HIT.l.
