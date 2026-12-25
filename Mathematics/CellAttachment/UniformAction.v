From HoTTM.Mathematics.CellAttachment Require Export Words.
From HoTTM.Mathematics.CellAttachment Require Export Uniform.
Local Notation O := Nat.zero.
Local Notation S := Nat.succ.
Definition sound : ∏ n, Sound n.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X Y J r z H P g. exact (start_action J (H Two.one) (H Two.zero) P g).
  - intros k ih X Y J r z H P g.
    pose (K := outline (S k) X r).
    pose (U := @ap X Y J r.1 r.2.1).
    pose (f := λ x ↦ g (J x)).
    pose (m := λ p : r.1 = r.2.1 ↦ compare J g (refl (U p)) (refl _)).
    pose (q := sides J (x:=r.1) (y:=r.2.1) P f).
    pose (d := facets k J r H).
    refine '(change_rule k ih J r.2.2 (H south) (H north) d P g q m · _)%_eq.
    apply (ap (reduce_fan k J r.2.2 (H south) (H north) d P f (induction k)).1).
    refine '(ap (λ w ↦ (g z,(apd g (H north),(apd g (H south),w))) :
      fan k J r.2.2 (H south) (H north) d P f) _).
    apply (funext_equiv _ _). intro t.
    exact (side_action K J H (merid t)
      (@Suspension_rec_beta_merid (sphere k) X r.1 r.2.1 (outline k _ r.2.2) t)
      (refl _) g (refl _)).
Defined.

Section Computation.
  Context (n : Nat) (X : Type) (r : rim n X).
  Local Notation Y := (Fill n X r).
  Local Notation J := (@Fill.into n X r).
  Context (P : Y → Type) (f : ∏ x, P (J x)) (w : display n X Y J r P f (attached n X r)).
  Definition beta_cell : act n X Y J r P (section n X r P f w) (attached n X r) = w :=
    (sound n X Y J r Fill.tip (@Fill.seam n X r) P (section n X r P f w) · beta n X r P f w)%_eq.
End Computation.

(** Simultaneous attachments use one tip and seam family per label.
    The lower section is shared. Only the seam computation at this label
    is needed to recover the cell. *)
Section Family.
  Context (n : Nat) {X Y : Type} (J : X → Y) (r : rim n X)
    {z : Y} (H : ∏ t, J (outline n X r t) = z) (P : Y → Type)
    (f : ∏ x, P (J x)) (w : display n X Y J r P f (cap n X Y J r z H)).
  Local Notation A := (induction n X Y J r z H P f).
  Local Notation choice := ((A.2 w).1).
  Definition tip := choice.1.
  Definition belt := choice.2.
  Definition recover (trace : ∏ t, row (outline n X r) J H P f tip t)
    (rule : ∏ t, trace t = belt t) : A.1 (tip,trace) = w.
  Proof.
    refine '(ap A.1 _ · (A.2 w).2)%_eq.
    refine '(_ · (sigma_eta choice)⁻¹)%_eq.
    apply (ap (Sig.pair tip)).
    exact (funext_equiv _ _ rule).
  Defined.
End Family.
