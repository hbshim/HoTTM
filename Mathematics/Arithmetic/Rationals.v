(** * Rational numbers as the set quotient of fractions *)
From HoTTM.Mathematics.Arithmetic Require Export Fractions.
Declare Scope rational_scope.
Delimit Scope rational_scope with Q.
Local Open Scope integer_scope.

Module Rational.
  Import Fractions SignedLaws.
  Definition Rational : Type := SetQuotient same.
  Notation "'ℚ'" := Rational : type_scope.
  Bind Scope rational_scope with Rational.
  Definition value (a : Fraction) : ℚ := quot a.
  Definition ratio (x y : ℤ) (p : IntegerOrder.positive y) : ℚ :=
    value Fraction.literal {| numerator := x; denominator := y; positive := p |}.
  Definition of_integer (x : ℤ) : ℚ := value (integral x).
  Definition zero := of_integer 0.
  Definition one := of_integer 1.
  Definition carrier_set : is_set ℚ := quotient_is_set same.
  (** @math [5.2.30] Equality in the quotient recovers the fraction relation. *)
  Definition eq_fraction (a b : Fraction) : value a = value b ↔ same a b :=
    quotient_effective same_prop laws a b.
  Definition equal {a b : Fraction} (p : same a b) : value a = value b := Quotient.cocone p.
  Definition injective (x y : ℤ) (p : of_integer x = of_integer y) : x = y :=
    ((SignedLaws.one x)⁻¹ · (eq_fraction (integral x) (integral y)).1 p · SignedLaws.one y)%_eq.

  (* The two arguments use the same congruence law. Commutativity
     supplies the second descent with the same transitivity proof. *)
  Definition add : ℚ → ℚ → ℚ :=
    let compose := trans in
    let commutes := add_commutes in
    let respects := add_respects in
    quotient_binary_operation Fractions.add respects
      (λ a b c p ↦ compose _ _ _ (commutes a b)
        (compose _ _ _ (respects b c p a) (commutes c a))).
  Definition mul : ℚ → ℚ → ℚ :=
    let compose := trans in
    let commutes := mul_commutes in
    let respects := mul_respects in
    quotient_binary_operation Fractions.mul respects
      (λ a b c p ↦ compose _ _ _ (commutes a b)
        (compose _ _ _ (respects b c p a) (commutes c a))).
  Definition neg : ℚ → ℚ := quotient_map same same Fractions.neg neg_respects.
  Definition sub (x y : ℚ) := add x (neg y).

  Local Definition law1 (f g : ℚ → ℚ) (h : ∏ a, f (value a) = g (value a)) :
    ∏ x, f x = g x :=
    quotient_ind_prop (λ x ↦ HProp.literal {| carrier := _; witness := carrier_set (f x) (g x) |}) h.
  Local Definition law2 (f g : ℚ → ℚ → ℚ) (h : ∏ a b, f (value a) (value b) = g (value a) (value b)) :
    ∏ x y, f x y = g x y :=
    quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _; witness := carrier_set (f x y) (g x y) |}) h.
  Local Definition law3 (f g : ℚ → ℚ → ℚ → ℚ)
    (h : ∏ a b c, f (value a) (value b) (value c) = g (value a) (value b) (value c)) :
    ∏ x y z, f x y z = g x y z :=
    quotient_ind_prop3 (λ x y z ↦ HProp.literal {| carrier := _; witness := carrier_set (f x y z) (g x y z) |}) h.

  Local Opaque Integer.mul Integer.add Integer.neg.
  Local Ltac2 Notation "cross" :=
    apply (@Quotient.cocone Fraction same); unfold EndoRelatedPair.pred, same;
    cbn [Fractions.add Fractions.mul Fractions.neg integral Fraction.numerator Fraction.denominator].
  Definition add_comm : ∏ x y, add x y = add y x.
  Proof. apply law2. intros a b. cross. signed_identity. Defined.
  Definition mul_comm : ∏ x y, mul x y = mul y x.
  Proof. apply law2. intros a b. cross. signed_identity. Defined.
  Definition add_assoc : ∏ x y z, add (add x y) z = add x (add y z).
  Proof. apply law3. intros a b c. cross. signed_identity. Defined.
  Definition mul_assoc : ∏ x y z, mul (mul x y) z = mul x (mul y z).
  Proof. apply law3. intros a b c. cross. signed_identity. Defined.
  Definition distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z).
  Proof. apply law3. intros a b c. cross. signed_identity. Defined.
  Definition add_zero : ∏ x, add x zero = x.
  Proof. apply law1. intro a. cross. signed_identity. Defined.
  Definition mul_one : ∏ x, mul x one = x.
  Proof. apply law1. intro a. cross. signed_identity. Defined.
  Local Definition cancel_sum (z : ℤ) : z + (-z) = 0 := Integer.sub_self z.
  Definition add_neg : ∏ x, add x (neg x) = zero.
  Proof.
    apply law1. intro a. cross.
    rewrite (SignedLaws.neg_mul _ _).
    rewrite (cancel_sum _). signed_identity.
  Defined.

  Definition ring : CommutativeRing := CommutativeRing.literal {|
    carrier := ℚ; carrier_set := carrier_set; zero := zero; one := one;
    add := add; neg := neg; mul := mul; add_comm := add_comm; add_assoc := add_assoc;
    add_zero := add_zero; add_neg := add_neg; mul_comm := mul_comm; mul_assoc := mul_assoc;
    mul_one := mul_one; distrib := distrib |}.

  Definition embedding : RingHom SignedRing.ring ring.
  Proof.
    refine '(@RingHom.literal SignedRing.ring ring {| map := of_integer;
      preserves_zero := refl _; preserves_one := refl _; preserves_add := _;
      preserves_neg := λ _ ↦ refl _; preserves_mul := _ |}).
    - intros x y. change (of_integer (x + y) = add (of_integer x) (of_integer y)). cross. signed_identity.
    - intros x y. change (of_integer (x * y) = mul (of_integer x) (of_integer y)). cross. signed_identity.
  Defined.

  Definition numerator_zero (a : Fraction) (e : Fraction.numerator a = 0) : value a = zero.
  Proof. cross. rewrite e. signed_identity. Defined.

  Definition invert_fraction (a : Fraction) (h : value a = zero → Zero) :
    Divisibility.unit ring (value a).
  Proof.
    destruct a as [x y p]. destruct (IntegerOrder.sign x) as [e|[s|s]].
    - exact (disprove (h (numerator_zero (Fraction.Build_Fraction x y p) e))).
    - exists (ratio y x s). change (one = mul (ratio x y p) (ratio y x s)).
      cross. signed_identity.
    - exists (ratio (-y) (-x) s). change (one = mul (ratio x y p) (ratio (-y) (-x) s)).
      cross. rewrite (SignedLaws.left_one _). rewrite (SignedLaws.one _).
      rewrite (SignedLaws.comm y (-x)). rewrite (SignedLaws.neg_mul x y).
      rewrite (SignedLaws.comm x (-y)). rewrite (SignedLaws.neg_mul y x).
      exact (ap Integer.neg (SignedLaws.comm x y)).
  Defined.
  Definition invert : ∏ x : ℚ, (x = zero → Zero) → Divisibility.unit ring x :=
    quotient_ind_prop (λ x ↦ HProp.literal {| carrier := (x = zero → Zero) → Divisibility.unit ring x;
      witness := forall_prop (λ _ ↦ unit_is_prop ring x) |}) invert_fraction.
  Definition field : FieldStructure ring :=
    @FieldStructure.literal ring {| nontrivial := λ p ↦ IntegralDomainStructure.nontrivial SignedRing.domain
      (injective _ _ p); invert_nonzero := invert |}.
  (** @math [5.2.50] Invert a nonzero rational. *)
  Definition inverse (x : ℚ) (h : x = zero → Zero) := (invert x h).1.
  Definition divide (x y : ℚ) (h : y = zero → Zero) := mul x (inverse y h).

  (** Literal digits retain the signed reader and printer. In a rational
      expression the exact integer embedding supplies their value. *)
  Number Notation Integer.Integer Integer.Numerals.read Integer.Numerals.write : rational_scope.
  Coercion of_integer : Integer.Integer >-> Rational.
  Infix "+" := add : rational_scope.
  Infix "-" := sub : rational_scope.
  Notation "- x" := (neg x) : rational_scope.
  Infix "*" := mul : rational_scope.
  Notation "x // y" := (ratio x%Z y%Z One.pt) (at level 40, left associativity) : rational_scope.
End Rational.
Export (notations, coercions) Rational.
