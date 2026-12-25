(** Changing the endpoint description of a path, preserving readings of cells. *)
From HoTTM.Mathematics.CellAttachment Require Import Disc.

Definition shift_both {X Y : Type} (m : X → Y) {a x y : X} (p : a = x) (q : a = y) :
  ap m (move (@eq X) p q (refl a)) =
  move (@eq Y) (ap m p) (ap m q) (refl (m a)).
Proof. destruct p. destruct q. exact (refl _). Defined.
Definition slide {X : Type} {a b x y : X} (c : a = b) (p : b = x) (q : b = y) :
  move (@eq X) (c · p)%_eq (c · q)%_eq (refl a) = move (@eq X) p q (refl b).
Proof.
  elim c using eq_cod_rect.
  rewrite (Eq.unit p). rewrite (Eq.unit q). exact (refl _).
Defined.

Section Change.
  Context {X Y : Type} (via : X → Y)
    (Old : Y → Type) (New : X → Type) (m : ∏ x, Old (via x) ≃ New x).
  Definition change {x z : X} (r : x = z) (b : Old (via x)) (d : Old (via z)) :
    Sig.lift Old (ap via r) b d ≃ Sig.lift New r (m x b) (m z d).
  Proof.
    revert d. elim r using eq_dom_rect. intro d. exact (equiv_ap_equiv (m x) b d).
  Defined.
  Context (F : ∏ y, Old y) (H : ∏ x, New x)
    (c : ∏ x, m x (F (via x)) = H x).
  Definition read_edge {x : X} {b : Old (via x)} (p : H x = m x b) :
    F (via x) = b := equiv_injective (m x) (c x · p)%_eq.
  Definition restored {x : X} {b : Old (via x)} (p : H x = m x b) :
    ap (m x) (read_edge p) = (c x · p)%_eq :=
    Equiv.counit (equiv_ap_equiv (m x) (F (via x)) b) (c x · p)%_eq.
  Definition natural {x z : X} (r : x = z)
    {b : Old (via x)} {d : Old (via z)} (p : H x = m x b) (q : H z = m z d) :
    change r b d
      (move (Sig.lift Old (ap via r)) (read_edge p) (read_edge q) (apd F (ap via r))) =
    move (Sig.lift New r) p q (apd H r).
  Proof.
    revert d q. elim r using eq_dom_rect. intros d q.
    change (ap (m x) (move (@eq _) (read_edge p) (read_edge q) (refl (F (via x)))) =
      move (@eq _) p q (refl (H x))).
    refine '(shift_both (m x) (read_edge p) (read_edge q) · _)%_eq.
    rewrite (restored p). rewrite (restored q). exact (slide (c x) p q).
  Defined.
End Change.
