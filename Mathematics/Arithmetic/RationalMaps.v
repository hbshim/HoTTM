(** * Unital rational maps are order embeddings

    Reflect positivity of a positive integral multiple by repeatedly
    splitting a positive sum. The target needs no sign decision. *)
From HoTTM.Mathematics.Arithmetic Require Export RationalOrder RationalExtension.

Definition rational_extension_extends {R : CommutativeRing} (K : FieldStructure R)
  (P : PositiveCone R) (f : RingHom SignedRing.ring R) (z : ℤ) :
  rational_extension K P f (Rational.of_integer z) = f z :=
  RationalExtension.extends f (denominator_unit K P f) z.

Definition preserves_strict_order {A B : CommutativeRing} (P : PositiveCone A) (Q : PositiveCone B)
  (g : RingHom A B) (h : ∏ x, PositiveCone.positive P x → PositiveCone.positive Q (g x))
  (x y : A) (p : Order.lt P x y) : Order.lt Q (g x) (g y) :=
  transport (λ t ↦ HProp.carrier (PositiveCone.positive Q t))
    (RingHom.preserves_add g (CommutativeRing.neg A x) y ·
      ap (λ t ↦ CommutativeRing.add B t (g y)) (RingHom.preserves_neg g x))%_eq
    (h (@Order.difference A y x) p).

Module RationalMaps.
  Section Ordered.
    Context {R : CommutativeRing} (P : PositiveCone R) (L : LinearOrderStructure P)
      (g : RingHom Rational.ring R).
    Local Notation pos := (PositiveCone.positive P).
    Local Notation mul := (CommutativeRing.mul R).
    Local Notation add := (CommutativeRing.add R).
    Local Notation integer := (compose_hom g Rational.embedding).
    Local Open Scope integer_scope.
    Definition reflect_multiple (x : R) (n : ℕ) :
      pos (mul (integer (Integer.of_nat (Nat.succ n))) x) → pos x.
    Proof.
      elim n.
      - intro h. exact (transport (λ t ↦ HProp.carrier (pos t))
          (ap (λ t ↦ mul t x) (RingHom.preserves_one integer) · left_one R x)%_eq h).
      - intros k ih h. pose (z := Integer.of_nat (Nat.succ k)).
        assert (e : mul (integer (1 + z)) x = add x (mul (integer z) x)).
        { exact (ap (λ t ↦ mul t x) (RingHom.preserves_add integer 1 z) ·
            Ring.distrib_right (underlying_ring R) _ _ _ ·
            ap (λ t ↦ add t (mul (integer z) x)) (ap (λ t ↦ mul t x)
              (RingHom.preserves_one integer) · left_one R x)%_eq)%_eq. }
        refine '(PropTrunc_rec (HProp.witness (pos x)) _ (LinearOrderStructure.split_sum L x _
          (transport (λ t ↦ HProp.carrier (pos t)) e h))).
        intros [p|p]. exact p. exact (ih p).
    Defined.
    Definition positive_integer (z : ℤ) (p : IntegerOrder.positive z) : pos (integer z).
    Proof.
      destruct z as [|[k|k]].
      - exact (disprove p).
      - exact (positive_integer_image P integer k).
      - exact (disprove p).
    Defined.
    Definition reflect_denominator (d : ℤ) (p : IntegerOrder.positive d) (x : R)
      (h : pos (mul (integer d) x)) : pos x.
    Proof.
      destruct d as [|[k|k]].
      - exact (disprove p).
      - exact (reflect_multiple x k h).
      - exact (disprove p).
    Defined.
    Definition positive (x : ℚ) (h : RationalOrder.positive x) : pos (g x).
    Proof.
      refine '(PropTrunc_rec (HProp.witness (pos (g x))) _ h). intros [a [e p]].
      refine '(transport (λ t ↦ HProp.carrier (pos (g t))) e _).
      apply (reflect_denominator _ (Fraction.positive a)).
      exact (transport (λ t ↦ HProp.carrier (pos t))
        ((RingHom.preserves_mul g (Rational.of_integer (Fraction.denominator a)) (Rational.value a))⁻¹ ·
          ap g (RationalExtension.fraction_identity a))⁻¹%_eq (positive_integer _ p)).
    Defined.
    Definition preserves (x y : ℚ) (p : RationalOrder.lt x y) : Order.lt P (g x) (g y) :=
      preserves_strict_order RationalOrder.cone P g positive x y p.
    Definition reflects (x y : ℚ) (p : Order.lt P (g x) (g y)) : RationalOrder.lt x y.
    Proof.
      destruct (RationalOrder.compare x y) as [e|[h|h]].
      - exact (disprove (Order.irreflexive P (g y)
          (transport (λ t ↦ HProp.carrier (Order.lt P (g t) (g y))) e p))).
      - exact h.
      - exact (disprove (Order.weak P p (preserves y x h))).
    Defined.
    Definition injective (x y : ℚ) (e : g x = g y) : x = y.
    Proof.
      destruct (RationalOrder.compare x y) as [h|[h|h]]. exact h.
      - exact (disprove (Order.irreflexive P (g y)
          (transport (λ t ↦ HProp.carrier (Order.lt P t (g y))) e (preserves x y h)))).
      - exact (disprove (Order.irreflexive P (g y)
          (transport (λ t ↦ HProp.carrier (Order.lt P (g y) t)) e (preserves y x h)))).
    Defined.
  End Ordered.
End RationalMaps.
