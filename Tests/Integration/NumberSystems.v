(** A client of algebra and executable arithmetic, independent of both applications. *)
From HoTTM.Mathematics Require Import Algebra.OrderedRings Arithmetic.IntegerComparison.
Fail Check HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.fundamental_theorem_of_arithmetic.
Fail Check HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.fermat_little_theorem.
Fail Check HoTTM.Mathematics.Arithmetic.IntegerFactorization.integer_factorization.
Fail Check HoTTM.Mathematics.Arithmetic.Residues.Residue.

Definition Zring := underlying_ring SignedRing.ring.
Example same_set (R : Ring) :
  AbelianGroup.carrier (Ring.additive R) = Monoid.carrier (Ring.multiplicative R) := refl _.
Example same_set_proof (R : Ring) :
  AbelianGroup.carrier_set (Ring.additive R) = Monoid.carrier_set (Ring.multiplicative R) := refl _.
Example addition (R : Ring) :
  Group.multiply (AbelianGroup.group (Ring.additive R)) = Ring.add R := refl _.
Example multiplication (R : Ring) :
  Semigroup.multiply (Monoid.semigroup (Ring.multiplicative R)) = Ring.mul R := refl _.
Example additive_identity : AbelianGroup.identity (Ring.additive Zring) = 0%Z := refl _.
Example multiplicative_identity : Monoid.identity (Ring.multiplicative Zring) = 1%Z := refl _.
Example distinct_units : Ring.one Zring = Ring.zero Zring → Zero :=
  IntegralDomainStructure.nontrivial SignedRing.domain.
Example product : Ring.mul Zring (-3)%Z 4%Z = (-12)%Z := refl _.
Example sum : Ring.add Zring (-3)%Z 4%Z = 1%Z := refl _.

From HoTTM.Mathematics.Arithmetic Require Import RationalMaps Bisection.
Fail Check HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.fundamental_theorem_of_arithmetic.
Fail Check HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.fermat_little_theorem.
Fail Check HoTTM.Mathematics.Arithmetic.FormalBezout.integer_bezout.
Local Open Scope rational_scope.
Example halves : 2 // 4 = 1 // 2.
Proof. apply (Rational.eq_fraction _ _).2. exact (refl _). Defined.
Example mixed : 2 + (1 // 2) = 5 // 2 := refl _.
Example signed : ((-3) // 4) * (2 // 5) = (-6) // 20 := refl _.
(* Descent computes before choosing numerals or reducing the fractions. *)
Check (λ a b : Fraction ↦
  (refl _ : Rational.add (Rational.value a) (Rational.value b) =
    Rational.value (Fractions.add a b))).
Check (λ a b : Fraction ↦
  (refl _ : Rational.mul (Rational.value a) (Rational.value b) =
    Rational.value (Fractions.mul a b))).
Example hex : 0x0F + (-2) // 3 = 43 // 3 := refl _.
Fail Check (1 // 0).
Fail Check (1 // (-2)).
Example nonzero (e : 2 // 3 = Rational.zero) : Zero :=
  IntegerOrder.nonzero 2%Z One.pt ((Rational.eq_fraction _ _).1 e).
Example invert : Rational.inverse (2 // 3) nonzero = 3 // 2 := refl _.
Example extension : RingHom.map
    (rational_extension Rational.field RationalOrder.cone Rational.embedding) =
    RingHom.map (identity_hom Rational.ring) :=
  rational_extension_unique Rational.field RationalOrder.cone Rational.embedding
    (identity_hom Rational.ring) (λ _ ↦ refl _).

Example first : SqrtTwo.lower 1%nat = 2 // 2 := refl _.
Example second : SqrtTwo.upper 2%nat = 6 // 4 := refl _.
Example third : SqrtTwo.lower 3%nat = 11 // 8 := refl _.
Example fourth : SqrtTwo.upper 4%nat = 23 // 16 := refl _.
Example bound (i : ℕ) : SqrtTwo.upper i - SqrtTwo.lower i ≤ SqrtTwo.error i :=
  SqrtTwo.error_bound i.

Example extends (z : ℤ) :
    rational_extension Rational.field RationalOrder.cone Rational.embedding (Rational.of_integer z)
      = Rational.of_integer z :=
  rational_extension_extends Rational.field RationalOrder.cone Rational.embedding z.
Example ordered_extension {R : CommutativeRing} (K : FieldStructure R)
    (P : PositiveCone R) (L : LinearOrderStructure P) (f : RingHom SignedRing.ring R)
    (x y : ℚ) (p : x < y) :
    Order.lt P (rational_extension K P f x) (rational_extension K P f y) :=
  RationalMaps.preserves P L (rational_extension K P f) x y p.
