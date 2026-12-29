(** * Extension of the integer map by clearing denominators *)
From HoTTM.Mathematics.Arithmetic Require Export Rationals.

Module RationalExtension.
Section Extension.
  Context {R : CommutativeRing} (f : RingHom SignedRing.ring R).
  Local Notation n := Fraction.numerator.
  Local Notation d := Fraction.denominator.
  Local Notation plus := (CommutativeRing.add R).
  Local Notation times := (CommutativeRing.mul R).
  Local Notation opp := (CommutativeRing.neg R).
  Local Notation one := (CommutativeRing.one R).
  Local Notation assoc := (CommutativeRing.mul_assoc R).
  Local Notation comm := (CommutativeRing.mul_comm R).
  Local Notation right_one := (CommutativeRing.mul_one R).
  Local Notation N := (λ a ↦ f (n a)).
  Local Notation D := (λ a ↦ f (d a)).
  Context (units : ∏ a, Divisibility.unit R (D a)).

  Definition evaluate (a : Fraction) := times (N a) (units a).1.
  Definition clear_denominator (a : Fraction) : times (D a) (evaluate a) = N a :=
    ((assoc _ _ _)⁻¹ · ap (λ t ↦ times t (units a).1) (comm (D a) (N a)) ·
     assoc _ _ _ · ap (times (N a)) (units a).2⁻¹%_eq · right_one _)%_eq.
  Definition cancel (a : Fraction) (x y : R) (p : times (D a) x = times (D a) y) : x = y.
  Proof.
    pose (u := units a).
    assert (e : ∏ z, times u.1 (times (D a) z) = z).
    { intro z. exact ((assoc _ _ _)⁻¹ · ap (λ t ↦ times t z) (comm _ _ · u.2⁻¹)%_eq · left_one R z)%_eq. }
    exact ((e x)⁻¹ · ap (times u.1) p · e y)%_eq.
  Defined.
  Definition solves (a : Fraction) (v : R) (e : times (D a) v = N a) : evaluate a = v :=
    cancel a _ _ (clear_denominator a · e⁻¹)%_eq.
  Definition respects (a b : Fraction) (h : Fractions.same a b) : evaluate a = evaluate b.
  Proof.
    apply solves. apply (cancel b).
    exact ((assoc _ _ _)⁻¹ · ap (λ t ↦ times t (evaluate b)) (comm _ _) · assoc _ _ _ ·
      ap (times (D a)) (clear_denominator b) · comm _ _ ·
      (RingHom.preserves_mul f (n b) (d a))⁻¹ · ap f h⁻¹%_eq ·
      RingHom.preserves_mul f (n a) (d b) · comm _ _)%_eq.
  Defined.
  Definition extend : ℚ → R :=
    Quotient.rec Fractions.same _ (CommutativeRing.carrier_set R) evaluate respects.
  Definition extends (z : ℤ) : extend (Rational.of_integer z) = f z :=
    solves (Fractions.integral z) (f z)
      (ap (λ t ↦ times t (f z)) (RingHom.preserves_one f) · left_one R _)%_eq.

  Definition multiply (a b : Fraction) :
    evaluate (Fractions.mul a b) = times (evaluate a) (evaluate b).
  Proof.
    apply solves.
    exact (ap (λ t ↦ times t (times (evaluate a) (evaluate b))) (RingHom.preserves_mul f (d a) (d b)) ·
      ring_interchange R _ _ _ _ · ap (λ t ↦ times t _) (clear_denominator a) ·
      ap (times (N a)) (clear_denominator b) · (RingHom.preserves_mul f (n a) (n b))⁻¹)%_eq.
  Defined.
  Definition cross (a b : Fraction) : times (times (D a) (D b)) (evaluate a) =
    f (Integer.mul (n a) (d b)) :=
    (ap (λ t ↦ times t (evaluate a)) (comm _ _) · assoc _ _ _ ·
     ap (times (D b)) (clear_denominator a) · comm _ _ ·
     (RingHom.preserves_mul f (n a) (d b))⁻¹)%_eq.
  Definition add (a b : Fraction) :
    evaluate (Fractions.add a b) = plus (evaluate a) (evaluate b).
  Proof.
    apply solves.
    refine '(ap (λ t ↦ times t (plus (evaluate a) (evaluate b))) (RingHom.preserves_mul f (d a) (d b)) ·
      CommutativeRing.distrib R _ _ _ · _)%_eq.
    rewrite (cross a b). rewrite (comm (D a) (D b)). rewrite (cross b a).
    exact (RingHom.preserves_add f _ _)⁻¹%_eq.
  Defined.
  Definition extend_add : ∏ x y, extend (Rational.add x y) = plus (extend x) (extend y) :=
    quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _;
      witness := CommutativeRing.carrier_set R (extend (Rational.add x y)) (plus (extend x) (extend y)) |}) add.
  Definition extend_mul : ∏ x y, extend (Rational.mul x y) = times (extend x) (extend y) :=
    quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _;
      witness := CommutativeRing.carrier_set R (extend (Rational.mul x y)) (times (extend x) (extend y)) |}) multiply.
  Definition extend_zero : extend Rational.zero = CommutativeRing.zero R :=
    (extends _ · RingHom.preserves_zero f)%_eq.
  Definition extend_neg (x : ℚ) : extend (Rational.neg x) = opp (extend x).
  Proof.
    apply (group_cancel_left (additive_group R) (extend x)).
    exact ((extend_add x (Rational.neg x))⁻¹ · ap extend (Rational.add_neg x) · extend_zero ·
           (CommutativeRing.add_neg R _)⁻¹)%_eq.
  Defined.
  Definition hom : RingHom Rational.ring R :=
    @RingHom.literal Rational.ring R {| map := extend; preserves_zero := extend_zero;
      preserves_one := (extends _ · RingHom.preserves_one f)%_eq;
      preserves_add := extend_add; preserves_neg := extend_neg; preserves_mul := extend_mul |}.

  Definition fraction_identity (a : Fraction) :
    Rational.mul (Rational.of_integer (d a)) (Rational.value a) = Rational.of_integer (n a).
  Proof.
    apply (@Quotient.cocone Fraction Fractions.same).
    unfold EndoRelatedPair.pred, Fractions.same.
    cbn [Fractions.mul Fractions.integral Fraction.numerator Fraction.denominator].
    exact (SignedLaws.one _ · SignedLaws.comm _ _ ·
      ap (Integer.mul (n a)) (SignedLaws.left_one (d a))⁻¹%_eq)%_eq.
  Defined.
  Definition unique (g : RingHom Rational.ring R) (e : ∏ z, g (Rational.of_integer z) = f z) :
    ∏ q : ℚ, extend q = g q.
  Proof.
    refine '(quotient_ind_prop (λ q ↦ HProp.literal {| carrier := _;
      witness := CommutativeRing.carrier_set R (extend q) (g q) |}) _).
    intro a. apply (solves a).
    exact (ap (λ t ↦ times t (g (Rational.value a))) (e (d a))⁻¹%_eq ·
      (RingHom.preserves_mul g _ _)⁻¹ · ap g (fraction_identity a) · e (n a))%_eq.
  Defined.
End Extension.
End RationalExtension.

(** Every unital integer map takes positive integers to positive elements.
    Only the cone laws and inversion away from zero are needed here. *)
Section OrderedField.
  Context {R : CommutativeRing} (K : FieldStructure R) (P : PositiveCone R)
    (f : RingHom SignedRing.ring R).
  Local Notation pos := (PositiveCone.positive P).
  Local Open Scope integer_scope.

  Definition positive_integer_image (k : ℕ) : pos (f (Integer.of_nat (Nat.succ k))).
  Proof.
    elim k.
    - exact (transport (λ t ↦ HProp.carrier (pos t)) (RingHom.preserves_one f)⁻¹%_eq
        (PositiveCone.contains_one P)).
    - intros m ih.
      pose (z := Integer.of_nat (Nat.succ m)).
      assert (p : f (Integer.of_nat (Nat.succ (Nat.succ m))) =
        CommutativeRing.add R (CommutativeRing.one R) (f z)).
      { exact (RingHom.preserves_add f 1 z ·
          ap (λ t ↦ CommutativeRing.add R t (f z)) (RingHom.preserves_one f))%_eq. }
      exact (transport (λ t ↦ HProp.carrier (pos t)) p⁻¹%_eq
        (PositiveCone.sum P _ _ (PositiveCone.contains_one P) ih)).
  Defined.

  Definition denominator_unit (a : Fraction) : Divisibility.unit R (f (Fraction.denominator a)).
  Proof.
    apply (FieldStructure.invert_nonzero K).
    destruct a as [x [|[k|k]] s].
    - exact (disprove s).
    - intro e. exact (PositiveCone.excludes_zero P (transport (λ t ↦ HProp.carrier (pos t)) e
        (positive_integer_image k))).
    - exact (disprove s).
  Defined.

  (** @math [5.2.60] Extend the integer map to fractions by inverting denominators. *)
  Definition rational_extension : RingHom Rational.ring R :=
    RationalExtension.hom f denominator_unit.
  (** @math [5.2.70] The integer values force the extension. *)
  Theorem rational_extension_unique (g : RingHom Rational.ring R)
    (e : ∏ z, g (Rational.of_integer z) = f z) :
    RingHom.map rational_extension = RingHom.map g.
  Proof. exact (funext_equiv _ _ (RationalExtension.unique f denominator_unit g e)). Defined.
End OrderedField.
