From HoTTM.Mathematics Require Import HigherCells.
Higher Inductive Deck (I V E : Type) (i : V → I) (s t : E → V)
  (path : ∏ a : E, i (s a) = i (t a)) : I → Type :=
  pt : ∏ v : V, Deck I V E i s t path (i v);
  edge : ∏ (a : E) (k : Nat), transport (Deck I V E i s t path) (path a) (pt (s a)) = pt (t a);
  face : ∏ (e : E) (m : Nat), edge e m = edge e (Nat.succ m).

Section Methods.
  Context (I V E : Type) (i : V → I) (s t : E → V) (r : ∏ a : E, i (s a) = i (t a)).
  Local Notation F := (Deck I V E i s t r).
  Local Notation z := (pt I V E i s t r).
  Local Notation u := (edge I V E i s t r).
  Local Notation v := (face I V E i s t r).
  Context (P : ∏ j, F j → Type) (b : ∏ k, P (i k) (z k)).
  Local Notation R := (Deck_HIT.edge_lift I V E i s t r P b).
  Context (d : ∏ a n, R a (u a n))
    (w : ∏ a n, Sig.lift (R a) (v a n) (d a n) (d a (Nat.succ n))).
  Higher Definition fold : ∏ (j : I) (x : Deck I V E i s t r j), P j x :=
    pt => b; edge => d; face => w.
  Definition computes k : fold (i k) (z k) = b k := refl _.
  Definition supplied a n : fold_image_face a n = w a n := fold_beta_face a n.
  Fail Higher Definition missing : ∏ (j : I) (x : Deck I V E i s t r j), P j x :=
    pt => b; edge => d.
  Context (Y : Type) (f : V → Y) (g : ∏ e : E, Nat → f (s e) = f (t e))
    (h : ∏ e n, g e n = g e (Nat.succ n)).
  Higher Definition draw : ∏ j : I, Deck I V E i s t r j → Y :=
    edge => g; pt => f; face => h.
  Definition drawn a n : draw_image_face a n = h a n := draw_beta_face a n.
End Methods.
Print Assumptions supplied.
Print Assumptions drawn.

Higher Inductive Plain (I : Type) : I → Type :=
  origin : ∏ i : I, Plain I i;
  way : ∏ i : I, Nat → origin i = origin i;
  step : ∏ (i : I) (k : Nat), way i k = way i (Nat.succ k).
Fail Higher Inductive Routes (I : Type) (a : I) (r : Two → a = a) : I → Type :=
  z : ∏ x : Two, Routes I a r a;
  path : ∏ e : Two, Nat → transport (Routes I a r) (r e) (z Two.zero) = z Two.one;
  film : ∏ (e : Two) (k : Nat), path Two.zero k = path Two.one k.

(** Two incidences on the same vertices have independent index paths.
    Each has a sequence of routes, with faces comparing adjacent routes. *)

Definition src (_ : Two) := Two.zero.
Definition dst (_ : Two) := Two.one.
Section Stair.
  Context {I : Type} (a b : I) (s t : a = b).
  Definition pos : Two → I := Two.Two_rect (λ _ ↦ I) a b.
  Definition labels : ∏ e, pos (src e) = pos (dst e) := Two.Two_rect (λ _ ↦ a = b) s t.
  Definition Stair := Deck I Two Two pos src dst labels.
  Definition point := pt I Two Two pos src dst labels.
  Definition from_here : Stair a := point Two.zero.
  Definition to_there : Stair b := point Two.one.
  Definition run := edge I Two Two pos src dst labels.
  Definition sheet := face I Two Two pos src dst labels.
  Definition adjacent (e : Two) (n : Nat) : run e n = run e (Nat.succ n) := sheet e n.
  Fail Definition bad_index : Stair a := to_there.
  Fail Definition bad_transport : transport Stair t from_here = to_there := run Two.zero Nat.zero.
  Fail Definition reversed (n : Nat) : run Two.one (Nat.succ n) = run Two.one n := sheet Two.one n.
End Stair.

(** Reindex the family along an arbitrary function. The comparison with
    the old label is part of the stated boundary of the substituted edge. *)
Section Substitution.
  Context {J I : Type} (h : J → I) (x y : J) (r : x = y)
    (s t : h x = h y) (e : ap h r = t).
  Local Notation T := (Stair (h x) (h y) s t).
  Local Notation F := (λ j ↦ T (h j)).
  Local Notation v := (from_here (h x) (h y) s t).
  Local Notation w := (to_there (h x) (h y) s t).
  Definition edge_change : (transport T t v = w) → (transport F r v = w) :=
    Equiv.inverse (lift_reindex_eq_equiv h T e).
  Definition leg (n : Nat) : transport F r v = w :=
    edge_change (run (h x) (h y) s t Two.one n).
  Definition strip n : leg n = leg (Nat.succ n) :=
    ap edge_change (sheet (h x) (h y) s t Two.one n).
  Definition reindex_section (P : ∏ i, T i → Type) (g : ∏ i z, P i z) :
    ∏ j (z : F j), P (h j) z := λ j ↦ g (h j).
End Substitution.

Definition along {I : Type} {T D : I → Type} (f : ∏ i, T i → D i)
  {a b : I} (r : a = b) {x : T a} {y : T b} (p : transport T r x = y) :
  transport D r (f a x) = f b y.
Proof. revert x y p. elim r. intros i x y p. exact (ap (f i) p). Defined.
(** Compare the identity and the two-point swap. *)
Definition exchange := Two.Two_rect (λ _ ↦ Two) Two.one Two.zero.
Definition involutive : ∏ x, exchange (exchange x) = x.
Proof. intro x. destruct x. exact (refl _). exact (refl _). Defined.
Definition swap : Two ≃ Two :=
  quasi_invertible_map_to_equiv
    (QuasiInvertibleMap.Build_QuasiInvertibleMap Two Two exchange exchange
       (λ t ↦ (involutive t)⁻¹%_eq) involutive).
Definition underlying (A : Type) := A.
Definition over_type {A B : Type} (path : A = B) (z : A) :
  transport underlying path z = idtoequiv path z.
Proof. revert z. elim path. intros C z. exact (refl _). Defined.
Definition moved : transport underlying (ua swap) Two.zero = Two.one :=
  (over_type (ua swap) Two.zero · ap (λ f : Two ≃ Two ↦ f Two.zero) (ua_counit swap))%_eq.
Definition both := Stair Two Two (refl Two) (ua swap).
Definition counter (f : ∏ i : Type, both i → i)
  (z : f Two (from_here Two Two (refl Two) (ua swap)) = Two.zero) : Zero.
Proof.
  pose (pass := run Two Two (refl Two) (ua swap)).
  pose (l := @along Type both underlying f Two Two (refl Two) _ _ (pass Two.zero Nat.zero)).
  pose (r := @along Type both underlying f Two Two (ua swap) _ _ (pass Two.one Nat.zero)).
  apply two_one_ne_zero.
  exact (moved⁻¹ · (ap (transport underlying (ua swap)) z)⁻¹ · r · l⁻¹ · z)%_eq.
Defined.
Print Assumptions strip.
Print Assumptions counter.
