(** * Ordinary complex and quaternion norms over the real field *)
From HoTTM.Mathematics.Analysis Require Export NormLaws.
Import CutAddition RealRoot.
Local Opaque RationalScale.line RealRing.mul CutAddition.add CutAddition.neg.
Local Notation D := Dedekind.Real.Real.
Local Notation R := RealRing.ring.
Local Notation P := RealOrder.cone.
Local Notation T := RealOrder.linear.
Local Notation M := RealRing.mul.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation le := Dedekind.le.
Import NormLaws.
Module ComplexNorm.
  Local Notation C := (Complex R).
  Local Notation sq := (ComplexNumbers.norm_squared R).
  Local Notation bar := (ComplexNumbers.conjugate R).
  Local Notation mul := (ComplexNumbers.mul R).
  (** @math [5.5.50] $|x+iy|=\sqrt{x^2+y^2}$. *)
  Definition norm (x : C) := sqrt (sq x).
  Definition squared_nonnegative (x : C) : nn (sq x) :=
    nonneg (x := sq x) (ComplexNumbers.norm_nonnegative R P T x).
  Definition positive_or_zero (x : C) : nn (norm x) := nonnegative (sq x).
  Definition squared (x : C) : M (norm x) (norm x) = sq x := square _ (squared_nonnegative x).
  (** @math [5.5.60] Only the zero complex number has norm zero. *)
  Definition definite (x : C) (p : norm x = zero) : x = ComplexNumbers.zero R :=
    ComplexNumbers.definite R P T x (NormLaws.definite _ (squared_nonnegative x) p).
  (** @math [5.5.70] Conjugation preserves complex norm. *)
  Definition conjugate (x : C) : norm (bar x) = norm x := ap sqrt (Polarization.complex_conjugate R x).
  (** @math [5.5.10] Take square roots to get $|zw|=|z||w|$. *)
  Definition product (x y : C) : norm (mul x y) = M (norm x) (norm y) :=
    (ap sqrt (ComplexNumbers.norm_mul R x y) ·
     multiplicative _ _ (squared_nonnegative x) (squared_nonnegative y))%_eq.
  Definition real_part (x : C) : le (Complex.re x) (norm x) :=
    component _ _ (plus_right _ _ (square_nonnegative (Complex.im x))).
  (** @math [5.5.20] Controls the [distance on the real line](metrics.md). *)
  Definition triangle (x y : C) : le (norm (ComplexNumbers.add R x y)) (add (norm x) (norm y)).
  Proof.
    unfold norm. rewrite (Polarization.complex R x y).
    apply (NormLaws.triangle _ _ _ (squared_nonnegative x) (squared_nonnegative y)).
    exact (transport (λ z ↦ HProp.carrier (le (Polarization.complex_dot R x y) (sqrt z)))
      (ComplexNumbers.norm_mul R x (bar y) · ap (M (sq x)) (Polarization.complex_conjugate R y))%_eq
      (real_part (mul x (bar y)))).
  Qed.
End ComplexNorm.

Module QuaternionNorm.
  Local Notation H := (Quaternion R).
  Local Notation sq := (Hamilton.norm_squared R).
  Local Notation bar := (Hamilton.conjugate R).
  Local Notation mul := (Hamilton.mul R).
  (** @math [5.5.80] Take the square root of the sum of four coordinate squares. *)
  Definition norm (x : H) := sqrt (sq x).
  Definition squared_nonnegative (x : H) : nn (sq x) :=
    nonneg (x := sq x) (Hamilton.norm_nonnegative R P T x).
  Definition positive_or_zero (x : H) : nn (norm x) := nonnegative (sq x).
  Definition squared (x : H) : M (norm x) (norm x) = sq x := square _ (squared_nonnegative x).
  (** @math [5.5.90] Only the zero quaternion has norm zero. *)
  Definition definite (x : H) (p : norm x = zero) : x = Hamilton.zero R :=
    Hamilton.definite R P T x (NormLaws.definite _ (squared_nonnegative x) p).
  (** @math [5.5.100] Quaternion conjugation preserves norm. *)
  Definition conjugate (x : H) : norm (bar x) = norm x := ap sqrt (Polarization.quaternion_conjugate R x).
  (** @math [5.5.30] Multiplicativity survives noncommutativity. *)
  Definition product (x y : H) : norm (mul x y) = M (norm x) (norm y) :=
    (ap sqrt (Hamilton.norm_mul R x y) ·
     multiplicative _ _ (squared_nonnegative x) (squared_nonnegative y))%_eq.
  Definition real_part (x : H) : le (Complex.re (Quaternion.first x)) (norm x) :=
    transitive (ComplexNorm.real_part (Quaternion.first x))
      (monotone (plus_right (ComplexNumbers.norm_squared R (Quaternion.first x)) _
        (ComplexNorm.squared_nonnegative (Quaternion.second x)))).
  (** @math [5.5.40] $|p+q|\le |p|+|q|$. *)
  Definition triangle (x y : H) : le (norm (Hamilton.add R x y)) (add (norm x) (norm y)).
  Proof.
    unfold norm. rewrite (Polarization.quaternion R x y).
    apply (NormLaws.triangle _ _ _ (squared_nonnegative x) (squared_nonnegative y)).
    exact (transport (λ z ↦ HProp.carrier (le (Polarization.quaternion_dot R x y) (sqrt z)))
      (Hamilton.norm_mul R x (bar y) · ap (M (sq x)) (Polarization.quaternion_conjugate R y))%_eq
      (real_part (mul x (bar y)))).
  Qed.
End QuaternionNorm.
