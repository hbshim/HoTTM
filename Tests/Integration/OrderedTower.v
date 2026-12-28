(** Exercises the real fields and the concrete scalar tower in a fresh process. *)
From HoTTM.Mathematics Require Import NumberSystems.
Import NumberLine.
Local Opaque RationalScale.line RealRing.mul CutAddition.add CutAddition.neg.
Fail Check HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.fermat_little_theorem.
Fail Check HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.fundamental_theorem_of_arithmetic.
Example complex_unit : (i * i = -(1))%complex := ComplexNumbers.i_squared RealRing.ring.
Example ij : (quaternion i * j = k)%quaternion := Hamilton.ij RealRing.ring.
Example ji : (j * quaternion i = -k)%quaternion := Hamilton.ji RealRing.ring.
Example tower (n : ℕ) : quaternion (complex (of_natural n)) =
  scalar (Dedekind.rational (Rational.of_integer (Integer.of_nat n))) := refl _.
Example division (x : ℍ) (h : unequal x 0%quaternion) :
  (quaternion_inverse x h * x = 1)%quaternion := inverse_left x h.
Example product (x y : ℂ) :
  ComplexNorm.norm (x * y)%complex = (ComplexNorm.norm x * ComplexNorm.norm y)%real :=
  ComplexNorm.product x y.
Example triangle (x y : ℍ) :
  (QuaternionNorm.norm (x + y)%quaternion ≤ QuaternionNorm.norm x + QuaternionNorm.norm y)%real :=
  QuaternionNorm.triangle x y.
Example root : (SquareRootTwo.dedekind * SquareRootTwo.dedekind)%real =
    Dedekind.rational SquareRootTwo.two := BisectionValue.square.
(** Fix the field multiplication before specializing to a particular cut.
    Comparing the two lower predicates avoids expanding the entire
    bisection construction at different universe instances. *)
Local Lemma reflect_square (y : ℝ) (q : RationalScale.Q)
    (p : CommutativeRing.mul RealRing.ring y y = Dedekind.rational q)
    (x : Cauchy.Real.Real) (s : RealComparison.compare x = y) :
    CauchyField.mul x x = Cauchy.rational q.
Proof.
  apply RealComparison.injective.
  rewrite (CauchyField.compare_mul x x). rewrite s.
  rewrite (RealComparison.rational q). exact p.
Qed.
Example cauchy_root : CauchyField.mul SquareRootTwo.cauchy SquareRootTwo.cauchy =
    Cauchy.rational SquareRootTwo.two.
Proof.
  refine '(reflect_square _ _ BisectionValue.square SquareRootTwo.cauchy _).
  apply Dedekind.ext.
  - intros q h.
    exact (transport (λ L : Subset RationalScale.Q ↦ HProp.carrier (L q)) SquareRootTwo.agreement h).
  - intros q h.
    exact (transport (λ L : Subset RationalScale.Q ↦ HProp.carrier (L q)) SquareRootTwo.agreement⁻¹%_eq h).
Qed.
Example field_comparison : RingHom CauchyField.ring RealRing.ring := CauchyField.hom.
Example transport_product :
  transport (λ T : Type ↦ T → T → T) CauchyField.identification CauchyField.mul =
    RealRing.mul := CauchyField.transport_mul.
