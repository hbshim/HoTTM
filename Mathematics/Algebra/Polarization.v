(** * The real part of x times the conjugate of y *)
From HoTTM.Mathematics Require Export Algebra.Quaternions.
Module Polarization.
  Import RingIdentities.
  Section Coordinates.
    Context (R : CommutativeRing).
    Local Notation add := (CommutativeRing.add R).
    Local Notation mul := (CommutativeRing.mul R).
    Local Notation c := (ComplexNumbers.norm_squared R).
    Local Notation h := (Hamilton.norm_squared R).
    Definition complex_dot (x y : Complex R) :=
      Complex.re (ComplexNumbers.mul R x (ComplexNumbers.conjugate R y)).
    Definition quaternion_dot (x y : Quaternion R) :=
      Complex.re (Quaternion.first (Hamilton.mul R x (Hamilton.conjugate R y))).
    Definition complex (x y : Complex R) :
      c (ComplexNumbers.add R x y) =
      add (add (c x) (c y)) (add (complex_dot x y) (complex_dot x y)).
    Proof.
      unfold complex_dot. unfold ComplexNumbers.norm_squared. cbn [ComplexNumbers.norm_squared ComplexNumbers.add
        ComplexNumbers.mul ComplexNumbers.conjugate Complex.re Complex.im]. ring_identity R.
    Qed.
    Definition quaternion (x y : Quaternion R) :
      h (Hamilton.add R x y) =
      add (add (h x) (h y)) (add (quaternion_dot x y) (quaternion_dot x y)).
    Proof.
      unfold quaternion_dot. unfold Hamilton.norm_squared, ComplexNumbers.norm_squared. cbn [Hamilton.norm_squared Hamilton.add Hamilton.mul
        Hamilton.conjugate Quaternion.first Quaternion.second ComplexNumbers.ring
        CommutativeRing.add CommutativeRing.neg CommutativeRing.mul
        ComplexNumbers.norm_squared ComplexNumbers.add ComplexNumbers.mul
        ComplexNumbers.neg ComplexNumbers.conjugate Complex.re Complex.im].
      ring_identity R.
    Qed.
    Definition complex_conjugate (x : Complex R) : c (ComplexNumbers.conjugate R x) = c x.
    Proof.
      unfold ComplexNumbers.norm_squared. cbn [ComplexNumbers.norm_squared ComplexNumbers.conjugate Complex.re Complex.im]. ring_identity R.
    Qed.
    Definition quaternion_conjugate (x : Quaternion R) : h (Hamilton.conjugate R x) = h x.
    Proof.
      unfold Hamilton.norm_squared, ComplexNumbers.norm_squared. cbn [Hamilton.norm_squared Hamilton.conjugate Quaternion.first Quaternion.second
        ComplexNumbers.ring CommutativeRing.neg ComplexNumbers.norm_squared
        ComplexNumbers.neg ComplexNumbers.conjugate Complex.re Complex.im]. ring_identity R.
    Qed.
  End Coordinates.
End Polarization.
