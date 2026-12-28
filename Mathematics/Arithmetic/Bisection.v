(** * Dyadic bisection for the positive square root of two

    A state stores just the lower numerator and the common denominator.
    The upper numerator is its successor. A step doubles the denominator
    exactly once, independently of the outcome of the comparison. *)
From HoTTM.Mathematics.Arithmetic Require Export RationalOrder.

Module Dyadic.
  Local Open Scope integer_scope.
  Import SignedLaws.
  Local Notation n := Fraction.numerator.
  Local Notation d := Fraction.denominator.
  Definition next (a : Fraction) := Fraction.literal {|
    numerator := n a + 1; denominator := d a; positive := Fraction.positive a |}.
  Definition left (a : Fraction) := Fraction.literal {|
    numerator := n a + n a; denominator := d a + d a;
    positive := IntegerOrder.sum _ _ (Fraction.positive a) (Fraction.positive a) |}.
  Definition right (a : Fraction) := next (left a).
  Definition step (a : Fraction) := Fraction.literal {|
    numerator := 1; denominator := d a; positive := Fraction.positive a |}.
  Local Opaque Integer.mul Integer.add.
  Local Ltac2 Notation "clear_fractions" :=
    apply (@Quotient.cocone Fraction Fractions.same);
    unfold EndoRelatedPair.pred, Fractions.same;
    cbn [Fractions.add Fractions.mul Fractions.integral left right next step
         Fraction.numerator Fraction.denominator]; signed_identity.
  Definition same_left (a : Fraction) : Rational.value (left a) = Rational.value a.
  Proof. clear_fractions. Defined.
  Definition same_right (a : Fraction) : Rational.value (next (right a)) = Rational.value (next a).
  Proof. clear_fractions. Defined.
  Definition advance (a : Fraction) :
    Rational.add (Rational.value a) (Rational.value (step a)) = Rational.value (next a).
  Proof. clear_fractions. Defined.
  Definition half (a : Fraction) :
    Rational.value (step (left a)) = Rational.mul (1 // 2)%Q (Rational.value (step a)).
  Proof.
    change (Rational.value (step (left a)) = Rational.mul (Rational.ratio 1 (1 + 1) One.pt)
      (Rational.value (step a))). clear_fractions.
  Defined.
End Dyadic.

Module SqrtTwo.
  Import Dyadic Rational.
  Local Open Scope rational_scope.
  Definition two := of_integer 2%Z.
  Definition square (x : ℚ) := x * x.
  Definition lower_at (a : Fraction) := value a.
  Definition upper_at (a : Fraction) := value (next a).
  Definition middle (a : Fraction) := value (right a).
  Definition width (a : Fraction) := value (step a).

  Definition choose (a : Fraction) : Sum (square (middle a) ≤ two) (two ≤ square (middle a)).
  Proof.
    destruct (RationalOrder.compare (square (middle a)) two) as [e|[p|q]].
    - apply Sum.inl. rewrite e. exact (Order.irreflexive RationalOrder.cone _).
    - exact (Sum.inl (Order.weak RationalOrder.cone p)).
    - exact (Sum.inr (Order.weak RationalOrder.cone q)).
  Defined.
  Definition bisect (a : Fraction) : Fraction :=
    Sum.Sum_rect _ _ (λ _ ↦ Fraction) (λ _ ↦ right a) (λ _ ↦ left a) (choose a).
  Definition start := Fractions.integral 1%Z.
  Definition state : ℕ → Fraction := Nat.Nat_rect (λ _ ↦ Fraction) start (λ _ ↦ bisect).
  Definition lower (k : ℕ) := lower_at (state k).
  Definition upper (k : ℕ) := upper_at (state k).
  Definition error : ℕ → ℚ := Nat.Nat_rect (λ _ ↦ ℚ) one (λ _ ↦ mul (1 // 2)).

  Definition width_positive (a : Fraction) : RationalOrder.positive (width a) :=
    RationalOrder.intro (step a) One.pt.
  Definition ordered (a : Fraction) : lower_at a < upper_at a.
  Proof.
    pose (p := Order.translate RationalOrder.cone (value a) zero (width a)
      ((Order.lt_zero RationalOrder.cone _).2 (width_positive a))).
    exact (transport (λ t ↦ HProp.carrier (value a < t)) (advance a)
      (transport (λ t ↦ HProp.carrier (t < add (value a) (width a))) (add_zero (value a)) p)).
  Defined.
  Definition left_order (a : Fraction) : lower_at a < middle a :=
    transport (λ t ↦ HProp.carrier (t < middle a)) (same_left a) (ordered (left a)).
  Definition right_order (a : Fraction) : middle a < upper_at a :=
    transport (λ t ↦ HProp.carrier (middle a < t)) (same_right a) (ordered (right a)).

  Definition nesting (a : Fraction) :
    (lower_at a ≤ lower_at (bisect a)) × (upper_at (bisect a) ≤ upper_at a).
  Proof.
    unfold bisect. elim (choose a) using Sum.Sum_rect.
    - intro p. refine '(_, _).
      + exact (Order.weak RationalOrder.cone (left_order a)).
      + exact (transport (λ t ↦ HProp.carrier (t ≤ upper_at a)) (same_right a)⁻¹%_eq
          (Order.irreflexive RationalOrder.cone _)).
    - intro q. refine '(_, _).
      + exact (transport (λ t ↦ HProp.carrier (lower_at a ≤ t)) (same_left a)⁻¹%_eq
          (Order.irreflexive RationalOrder.cone _)).
      + exact (Order.weak RationalOrder.cone (right_order a)).
  Defined.

  Definition halving (a : Fraction) : width (bisect a) = (1 // 2) * width a.
  Proof. unfold bisect. elim (choose a) using Sum.Sum_rect. all: intro h; exact (half a). Defined.
  Definition width_error (k : ℕ) : width (state k) = error k.
  Proof.
    elim k. exact (refl _).
    intros i ih. exact (halving (state i) · ap (mul (1 // 2)) ih)%_eq.
  Defined.
  Definition exact_error (k : ℕ) : upper k - lower k = error k :=
    (add_comm (upper k) (neg (lower k)) ·
      ap (add (neg (lower k))) (advance (state k))⁻¹%_eq ·
      @Order.cancel_opp ring (lower k) (width (state k)) · width_error k)%_eq.

  Definition straddles (a : Fraction) :=
    (square (lower_at a) ≤ two) × (two ≤ square (upper_at a)).
  Definition preserve (a : Fraction) (h : straddles a) : straddles (bisect a).
  Proof.
    unfold bisect. elim (choose a) using Sum.Sum_rect.
    - intro p. refine '(p, _).
      exact (transport (λ t ↦ HProp.carrier (two ≤ square t)) (same_right a)⁻¹%_eq h.2).
    - intro q. apply Sig.pair. 2: exact q.
      exact (transport (λ t ↦ HProp.carrier (square t ≤ two)) (same_left a)⁻¹%_eq h.1).
  Defined.
  Definition initial : straddles start.
  Proof.
    refine '(_, _).
    - apply (Order.weak RationalOrder.cone).
      exact (RationalOrder.intro (Fractions.integral 1%Z) One.pt).
    - apply (Order.weak RationalOrder.cone).
      exact (RationalOrder.intro (Fractions.integral 2%Z) One.pt).
  Defined.
  Definition squares (k : ℕ) : straddles (state k) :=
    Nat.Nat_rect (λ i ↦ straddles (state i)) initial (λ i ↦ preserve (state i)) k.
  Definition nonnegative (k : ℕ) : zero ≤ lower k.
  Proof.
    elim k.
    - apply (Order.weak RationalOrder.cone).
      exact ((Order.lt_zero RationalOrder.cone _).2 (RationalOrder.intro start One.pt)).
    - intros i ih. exact (Order.le_trans RationalOrder.cone RationalOrder.linear ih (nesting (state i)).1).
  Defined.
  Definition nested (k : ℕ) :
    (lower k ≤ lower (Nat.succ k)) × (upper (Nat.succ k) ≤ upper k) := nesting (state k).
  Definition error_bound (k : ℕ) : upper k - lower k ≤ error k :=
    transport (λ t ↦ HProp.carrier (t ≤ error k)) (exact_error k)⁻¹%_eq
      (Order.irreflexive RationalOrder.cone _).
End SqrtTwo.
