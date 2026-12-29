(** * The ordered Cauchy field and comparison over the rationals

    Transport the field along the classical comparison. This is a field
    of values. Evaluation of a supplied name remains independent of this
    classical construction. *)
From HoTTM.Mathematics Require Export Analysis.RealEmbedding Algebra.Reindex.
Local Opaque RationalScale.line.
Local Opaque RealRing.mul CutAddition.neg CutAddition.add LocatorSearch.classical_brackets.
Module CauchyField.
  Import RealComparison LocatorSearch.
  Local Monomorphic Definition e := LocatorSearch.comparison.
  Local Notation R := RealRing.ring.
  Local Notation C := Cauchy.Real.Real.
  Local Notation D := Dedekind.Real.Real.
  Local Monomorphic Definition s := Cauchy.carrier_set.
  Monomorphic Definition ring := Reindex.ring s R e.
  Monomorphic Definition field := Reindex.field s R e RealField.field.
  Monomorphic Definition cone := Reindex.cone s R e RealOrder.cone.
  Monomorphic Definition linear :=
    Reindex.linear s R e RealOrder.cone RealOrder.linear.
  Monomorphic Definition hom := Reindex.hom s R e.
  Definition zero := CommutativeRing.zero ring.
  Definition one := CommutativeRing.one ring.
  Definition add := CommutativeRing.add ring.
  Definition neg := CommutativeRing.neg ring.
  Definition mul := CommutativeRing.mul ring.
  Definition compare_add (x y : C) : compare (add x y) = CutAddition.add (compare x) (compare y) :=
    RingHom.preserves_add hom x y.
  Definition compare_mul (x y : C) : compare (mul x y) = RealRing.mul (compare x) (compare y) :=
    RingHom.preserves_mul hom x y.
  Definition compare_neg (x : C) : compare (neg x) = CutAddition.neg (compare x) :=
    RingHom.preserves_neg hom x.
  Definition inverse (x : C) (p : unequal x zero) := (FieldStructure.invert_nonzero field x p).1.
  Definition compare_inverse (x : C) (p : unequal x zero) (q : unequal (compare x) CutAddition.zero) :
    compare (inverse x p) = RealField.inverse (compare x) q :=
    inverse_unique R (compare x) _ _ ((RingHom.preserves_one hom)⁻¹ ·
      ap compare (FieldStructure.invert_nonzero field x p).2 · compare_mul x (inverse x p))%_eq
      (RealField.invert _ q).2.
  Definition strict (x y : C) : Order.lt cone x y = Cauchy.lt x y :=
    (Reindex.strict s R e RealOrder.cone x y · RealOrder.strict (compare x) (compare y) ·
      (RealComparison.strict x y)⁻¹)%_eq.
  Definition weak (x y : C) : Order.le cone x y = Cauchy.le x y :=
    (ap (λ H : HProp ↦ negation_prop H) (Reindex.strict s R e RealOrder.cone y x) ·
      RealOrder.weak (compare x) (compare y))%_eq.
  Monomorphic Definition embedding :=
    @Reindex.lift C s R e RationalScale.ring RealEmbedding.embedding Cauchy.rational rational.

  Monomorphic Definition identification := ua e.
  (** @math [6.3.70] Addition transports along the identification of the two real lines. *)
  Definition transport_add : transport (λ T : Type ↦ T → T → T) identification add = CutAddition.add :=
    OperationTransport.binary e (CommutativeRing.add R).
  (** @math [6.3.60] Multiplication travels across the identification. *)
  Definition transport_mul : transport (λ T : Type ↦ T → T → T) identification mul = RealRing.mul :=
    OperationTransport.binary e (CommutativeRing.mul R).
  Definition transport_neg : transport (λ T : Type ↦ T → T) identification neg = CutAddition.neg :=
    OperationTransport.unary e (CommutativeRing.neg R).
  Definition transport_zero : transport (λ T : Type ↦ T) identification zero = CutAddition.zero :=
    (transport_ua e zero · RingHom.preserves_zero hom)%_eq.
  Definition transport_one : transport (λ T : Type ↦ T) identification one = CutAddition.one :=
    (transport_ua e one · RingHom.preserves_one hom)%_eq.
  (** @math [6.3.80] The two rational embeddings agree after transport. *)
  Definition transport_rational (q : RationalScale.Q) :
    transport (λ T : Type ↦ T) identification (Cauchy.rational q) = Dedekind.rational q :=
    (transport_ua e _ · rational q)%_eq.
  (** @math [6.3.90] Transporting the weak order gives the cut order. *)
  Definition transport_le :
    transport (λ T : Type ↦ T → T → HProp) identification Cauchy.le = Dedekind.le :=
    OperationTransport.relation e Dedekind.le.
  (** @math [6.3.100] The strict orders agree under the same identification. *)
  Definition transport_lt :
    transport (λ T : Type ↦ T → T → HProp) identification Cauchy.lt = Dedekind.lt.
  Proof.
    refine '(ap (transport (λ T : Type ↦ T → T → HProp) identification) _
      · OperationTransport.relation e Dedekind.lt)%_eq.
    exact (funext_equiv _ _ (λ x ↦ funext_equiv _ _ (RealComparison.strict x))).
  Defined.
End CauchyField.
