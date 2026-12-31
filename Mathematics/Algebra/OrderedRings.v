(** * Strict order via a positive cone

    Cotransitivity gives the weak order by negation. Neither total sign
    decisions nor a procedure for comparing arbitrary reals is required. *)
From HoTTM.Mathematics.Algebra Require Export Rings.

Structure PositiveCone (R : CommutativeRing) :=
  positive : R → HProp;
  excludes_zero : positive (CommutativeRing.zero R) → Zero;
  contains_one : positive (CommutativeRing.one R);
  sum : ∏ x y, positive x → positive y → positive (CommutativeRing.add R x y);
  product : ∏ x y, positive x → positive y → positive (CommutativeRing.mul R x y).

Structure LinearOrderStructure {R : CommutativeRing} (P : PositiveCone R) :=
  tight : ∏ x, (PositiveCone.positive P x → Zero) →
    (PositiveCone.positive P (CommutativeRing.neg R x) → Zero) → x = CommutativeRing.zero R;
  split_sum : ∏ x y, PositiveCone.positive P (CommutativeRing.add R x y) →
    PropTrunc (Sum (PositiveCone.positive P x) (PositiveCone.positive P y)).

Module Order.
Section Laws.
  Context {R : CommutativeRing} (P : PositiveCone R).
  Local Notation pos := (PositiveCone.positive P).
  Local Notation zero := (CommutativeRing.zero R).
  Local Notation plus := (CommutativeRing.add R).
  Local Notation opp := (CommutativeRing.neg R).
  Local Notation times := (CommutativeRing.mul R).
  Definition sign (x : R) := Sum (x = zero) (Sum (pos x) (pos (opp x))).
  Definition difference (x y : R) := plus (opp y) x.
  Definition lt (x y : R) := pos (difference y x).
  Definition le (x y : R) := negation_prop (lt y x).
  Definition apart (x y : R) := merely (Sum (lt x y) (lt y x)).

  Definition cancel (x y : R) : plus x (difference y x) = y :=
    ((CommutativeRing.add_assoc R _ _ _)⁻¹ ·
     ap (λ t ↦ plus t y) (CommutativeRing.add_neg R x) · left_zero R y)%_eq.

  Definition cancel_opp (x y : R) : difference (plus x y) x = y :=
    undo_left (additive_group R) x y.

  Definition chain (x y z : R) :
    plus (difference y x) (difference z y) = difference z x :=
    (CommutativeRing.add_assoc R _ _ _ · ap (plus (opp x)) (cancel y z))%_eq.

  Definition opposite (x y : R) : opp (difference y x) = difference x y.
  Proof.
    apply (group_cancel_left (additive_group R) (difference y x)).
    exact (CommutativeRing.add_neg R _ · (Group.inverse_left (additive_group R) x)⁻¹ ·
      (chain x y x)⁻¹)%_eq.
  Defined.

  Definition irreflexive (x : R) : lt x x → Zero :=
    λ p ↦ PositiveCone.excludes_zero P
      (transport (λ t ↦ HProp.carrier (pos t)) (Group.inverse_left (additive_group R) x) p).

  Definition transitive {x y z : R} (p : lt x y) (q : lt y z) : lt x z :=
    transport (λ t ↦ HProp.carrier (pos t)) (chain x y z) (PositiveCone.sum P _ _ p q).
  Definition weak {x y : R} (p : lt x y) : le x y := λ q ↦ irreflexive x (transitive p q).
  Definition lt_zero (x : R) : lt zero x ↔ pos x.
  Proof.
    pose (e := ((left_zero R (difference x zero))⁻¹ · cancel zero x)%_eq).
    exact (transport (λ t ↦ HProp.carrier (pos t)) e,
           transport (λ t ↦ HProp.carrier (pos t)) e⁻¹%_eq).
  Defined.
  Definition translate (t x y : R) (p : lt x y) : lt (plus t x) (plus t y).
  Proof.
    assert (e : difference y x = difference (plus t y) (plus t x)).
    { apply (group_cancel_left (additive_group R) (plus t x)).
      exact (CommutativeRing.add_assoc R t x _ · ap (plus t) (cancel x y) ·
             (cancel _ _)⁻¹)%_eq. }
    exact (transport (λ u ↦ HProp.carrier (pos u)) e p).
  Defined.
  Definition multiply (t x y : R) (h : pos t) (p : lt x y) : lt (times t x) (times t y).
  Proof.
    assert (e : times t (difference y x) = difference (times t y) (times t x)).
    { apply (group_cancel_left (additive_group R) (times t x)).
      exact ((CommutativeRing.distrib R t x _)⁻¹ · ap (times t) (cancel x y) ·
             (cancel _ _)⁻¹)%_eq. }
    exact (transport (λ u ↦ HProp.carrier (pos u)) e (PositiveCone.product P _ _ h p)).
  Defined.

  (** A sign, when given, is unique. This uses only the cone axioms
      and the set of elements of the ring. No sign decision is needed. *)
  Definition sign_is_prop (x : R) : is_prop (sign x).
  Proof.
    assert (nz : ∏ y, pos y → y = zero → Zero).
    { intros y p e. revert p. elim e using eq_cod_rect. exact (PositiveCone.excludes_zero P). }
    assert (negative : pos (opp x) → x = zero → Zero).
    { intros q e. apply (nz (opp x) q).
      exact ((CommutativeRing.add_zero R _)⁻¹ · ap (plus (opp x)) e⁻¹%_eq ·
        Group.inverse_left (additive_group R) x)%_eq. }
    assert (both : pos x → pos (opp x) → Zero).
    { intros p q. exact (nz _ (PositiveCone.sum P _ _ p q) (CommutativeRing.add_neg R x)). }
    intros [e|[p|q]] [f|[r|s]].
    - exact (ap Sum.inl (CommutativeRing.carrier_set R x zero e f)).
    - exact (disprove (nz x r e)).
    - exact (disprove (negative s e)).
    - exact (disprove (nz x p f)).
    - exact (ap Sum.inr (ap Sum.inl (HProp.witness (pos x) p r))).
    - exact (disprove (both p s)).
    - exact (disprove (negative q f)).
    - exact (disprove (both r q)).
    - exact (ap Sum.inr (ap Sum.inr (HProp.witness (pos (opp x)) q s))).
  Defined.

  Definition linear_of_sign (dec : ∏ x, sign x) : LinearOrderStructure P.
  Proof.
    refine 'LinearOrderStructure.literal {| tight := _; split_sum := _ |}.
    - intros x no neg. destruct (dec x) as [e|[p|p]].
      + exact e.
      + exact (disprove (no p)).
      + exact (disprove (neg p)).
    - intros x y h. destruct (dec x) as [e|[p|p]].
      + apply ptr. apply Sum.inr.
        exact (transport (λ t ↦ HProp.carrier (pos t))
          (ap (λ t ↦ plus t y) e · left_zero R y)%_eq h).
      + exact (ptr (Sum.inl p)).
      + apply ptr. apply Sum.inr. exact (transport (λ t ↦ HProp.carrier (pos t))
          (cancel_opp x y) (PositiveCone.sum P _ _ p h)).
  Defined.

  Context (L : LinearOrderStructure P).
  Definition cotransitive (x y z : R) (p : lt x z) : PropTrunc (Sum (lt x y) (lt y z)) :=
    LinearOrderStructure.split_sum L _ _
      (transport (λ t ↦ HProp.carrier (pos t)) (chain x y z)⁻¹%_eq p).
  Definition mixed {x y z : R} (p : le x y) (q : lt y z) : lt x z.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (lt x z)) _ (cotransitive y x z q)).
    intros [h|h]. exact (disprove (p h)). exact h.
  Defined.
  Definition mixed_right {x y z : R} (p : lt x y) (q : le y z) : lt x z.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (lt x z)) _ (cotransitive x z y p)).
    intros [h|h]. exact h. exact (disprove (q h)).
  Defined.
  Definition le_trans {x y z : R} (p : le x y) (q : le y z) : le x z :=
    λ h ↦ q (mixed_right h p).
  Definition antisymmetric {x y : R} (p : le x y) (q : le y x) : x = y.
  Proof.
    pose (e := LinearOrderStructure.tight L (difference y x) q
      (λ h ↦ p (transport (λ t ↦ HProp.carrier (pos t)) (opposite x y) h))).
    exact ((CommutativeRing.add_zero R x)⁻¹ · ap (plus x) e⁻¹%_eq · cancel x y)%_eq.
  Defined.
End Laws.
End Order.
