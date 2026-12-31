(** * Division in the Dedekind reals *)
From HoTTM.Mathematics.Analysis Require Export RealOrder Reciprocal.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation O := Ground.zero.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation pos := PositiveProduct.positive.
Module RealField.
  Import RealRing.
  Local Notation R := RealRing.ring.
  Definition positive_inverse (x : D) (p : pos x) : Divisibility.unit R x :=
    (Reciprocal.reciprocal x p,
      (mul_nn x _ (PositiveProduct.weak x p)
        (PositiveProduct.weak (Reciprocal.reciprocal x p) (Reciprocal.positive x))
        · Reciprocal.product x p)⁻¹%_eq).
  Definition invert (x : D) (h : unequal x zero) : Divisibility.unit R x.
  Proof.
    pose (invert_positive := positive_inverse).
    destruct (RealOrder.sign x) as [e|[p|p]].
    - exact (disprove (h e)).
    - exact (invert_positive x p).
    - destruct (invert_positive (neg x) p) as [y k].
      exact (neg y,(k · RingIdentities.neg_mul R x y · (RingIdentities.mul_neg R x y)⁻¹)%_eq).
  Defined.
  Definition nontrivial : unequal one zero :=
    λ h ↦ reflexive O (transport (λ x ↦ HProp.carrier (pos x)) h GroundProduct.positive_one).
  Monomorphic Definition field : FieldStructure R := @FieldStructure.literal R {|
    nontrivial := nontrivial; invert_nonzero := invert |}.
  Definition inverse (x : D) (h : unequal x zero) := (invert x h).1.
  Definition inverse_law (x : D) (h : unequal x zero) : mul x (inverse x h) = one :=
    (invert x h).2⁻¹%_eq.
End RealField.
