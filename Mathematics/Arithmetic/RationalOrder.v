(** * The sign of a fraction is independent of its representative. *)
From HoTTM.Mathematics.Arithmetic Require Export Rationals.

Module RationalOrder.
  Import Rational.
  Local Open Scope integer_scope.
  Local Notation n := Fraction.numerator.
  Local Notation d := Fraction.denominator.
  Local Notation pos := IntegerOrder.positive.

  Definition positive (x : ℚ) : HProp :=
    exists_merely (λ a : Fraction ↦ (value a = x) × pos (n a)).
  Definition intro (a : Fraction) (p : pos (n a)) : positive (value a) :=
    ptr (@Sig.pair _ (λ b ↦ (value b = value a) × pos (n b)) a (refl _,p)).

  Definition excludes_zero (h : positive zero) : Zero.
  Proof.
    refine '(PropTrunc_rec (HProp.witness empty_prop) _ h). intros [a [e s]].
    pose (p := (eq_fraction a (Fractions.integral 0)).1 e).
    exact (IntegerOrder.nonzero _ s ((SignedLaws.one _)⁻¹ · p)%_eq).
  Defined.

  Definition sum (x y : ℚ) : positive x → positive y → positive (add x y).
  Proof.
    intros p q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [a [e s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [b [f t]].
    rewrite <- e. rewrite <- f.
    exact (intro (Fractions.add a b) (IntegerOrder.sum _ _
      (IntegerOrder.product _ _ s (Fraction.positive b))
      (IntegerOrder.product _ _ t (Fraction.positive a)))).
  Defined.
  Definition product (x y : ℚ) : positive x → positive y → positive (mul x y).
  Proof.
    intros p q. refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [a [e s]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ q). intros [b [f t]].
    rewrite <- e. rewrite <- f.
    exact (intro (Fractions.mul a b) (IntegerOrder.product _ _ s t)).
  Defined.

  Definition cone : PositiveCone ring :=
    @PositiveCone.literal ring {| positive := positive; excludes_zero := excludes_zero;
      contains_one := intro (Fractions.integral 1) One.pt; sum := sum; product := product |}.

  Definition nonzero (x : ℚ) (p : positive x) : x = zero → Zero :=
    λ e ↦ excludes_zero (transport (λ z ↦ HProp.carrier (positive z)) e p).
  Definition incompatible (x : ℚ) (p : positive x) (q : positive (neg x)) : Zero :=
    nonzero _ (sum _ _ p q) (add_neg x).
  Definition negative_nonzero (x : ℚ) (p : positive (neg x)) (e : x = zero) : Zero :=
    nonzero _ p (ap neg e)%_eq.

  (** Eliminate into a proposition, retaining the actual branch on representatives. *)
  Definition sign_prop (x : ℚ) : is_prop (Order.sign cone x).
  Proof.
    intros [e|[p|q]] [f|[r|s]].
    - exact (ap Sum.inl (carrier_set x zero e f)).
    - exact (disprove (nonzero x r e)).
    - exact (disprove (negative_nonzero x s e)).
    - exact (disprove (nonzero x p f)).
    - exact (ap Sum.inr (ap Sum.inl (HProp.witness (positive x) p r))).
    - exact (disprove (incompatible x p s)).
    - exact (disprove (negative_nonzero x q f)).
    - exact (disprove (incompatible x r q)).
    - exact (ap Sum.inr (ap Sum.inr (HProp.witness (positive (neg x)) q s))).
  Defined.
  Definition sign : ∏ x : ℚ, Order.sign cone x.
  Proof.
    refine '(quotient_ind_prop (λ x ↦ HProp.literal {| carrier := _; witness := sign_prop x |}) _).
    intro a. destruct (IntegerOrder.sign (n a)) as [e|[p|q]].
    - exact (Sum.inl (numerator_zero a e)).
    - exact (Sum.inr (Sum.inl (intro a p))).
    - exact (Sum.inr (Sum.inr (intro (Fractions.neg a) q))).
  Defined.
  Definition linear := Order.linear_of_sign cone sign.
  Definition lt (x y : ℚ) := Order.lt cone x y.
  Definition le (x y : ℚ) := Order.le cone x y.
  (** @math [5.2.40] Compare rationals by the sign of the difference. *)
  Definition compare (x y : ℚ) : Sum (x = y) (Sum (lt x y) (lt y x)).
  Proof.
    destruct (sign (@Order.difference ring y x)) as [e|[p|q]].
    - apply Sum.inl. exact ((add_zero x)⁻¹ · ap (add x) e⁻¹%_eq · @Order.cancel ring x y)%_eq.
    - exact (Sum.inr (Sum.inl p)).
    - apply Sum.inr. apply Sum.inr.
      exact (transport (λ t ↦ HProp.carrier (positive t)) (@Order.opposite ring x y) q).
  Defined.
  Definition decide_eq (x y : ℚ) : decidable (x = y).
  Proof.
    destruct (compare x y) as [e|[p|q]].
    - exact (Sum.inl e).
    - apply Sum.inr. intro e. exact (Order.irreflexive cone x
        (transport (λ t ↦ HProp.carrier (lt x t)) e⁻¹%_eq p)).
    - apply Sum.inr. intro e. exact (Order.irreflexive cone y
        (transport (λ t ↦ HProp.carrier (lt y t)) e q)).
  Defined.
End RationalOrder.

Infix "<" := RationalOrder.lt : rational_scope.
Infix "≤" := RationalOrder.le : rational_scope.
