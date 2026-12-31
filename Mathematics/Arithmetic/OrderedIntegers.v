(** * The sign of a signed integer is computational data. *)
From HoTTM.Mathematics Require Export Algebra.OrderedRings Arithmetic.IntegerComparison.
Local Open Scope integer_scope.

Module IntegerOrder.
  Definition positive (z : ℤ) : HProp.
  Proof.
    destruct z as [|[n|n]].
    - exact empty_prop.
    - exact unit_prop.
    - exact empty_prop.
  Defined.

  Definition sum (x y : ℤ) : positive x → positive y → positive (x + y).
  Proof.
    destruct x as [|[n|n]].
    - intro h. exact (disprove h).
    - destruct y as [|[m|m]].
      + intros _ h. exact (disprove h).
      + intros _ _. exact One.pt.
      + intros _ h. exact (disprove h).
    - intro h. exact (disprove h).
  Defined.

  Definition product (x y : ℤ) : positive x → positive y → positive (x * y).
  Proof.
    destruct x as [|[n|n]].
    - intro h. exact (disprove h).
    - destruct y as [|[m|m]].
      + intros _ h. exact (disprove h).
      + intros _ _. change (HProp.carrier (positive (Integer.of_nat
          (RocqNumberBridge.tail_mul (Nat.succ n) (Nat.succ m))))).
        rewrite (Comparison.tail_mul (Nat.succ n) (Nat.succ m)). exact One.pt.
      + intros _ h. exact (disprove h).
    - intro h. exact (disprove h).
  Defined.

  Monomorphic Definition cone : PositiveCone SignedRing.ring :=
    @PositiveCone.literal SignedRing.ring {| positive := positive;
      excludes_zero := id Zero; contains_one := One.pt; sum := sum; product := product |}.

  Definition sign (x : ℤ) : Order.sign cone x.
  Proof.
    destruct x as [|[n|n]].
    - exact (Sum.inl (refl _)).
    - exact (Sum.inr (Sum.inl One.pt)).
    - exact (Sum.inr (Sum.inr One.pt)).
  Defined.
  Definition linear := Order.linear_of_sign cone sign.
  Definition lt (x y : ℤ) := Order.lt cone x y.
  Definition le (x y : ℤ) := Order.le cone x y.
  Definition compare (x y : ℤ) : Sum (x = y) (Sum (lt x y) (lt y x)).
  Proof.
    destruct (sign (@Order.difference SignedRing.ring y x)) as [e|[p|p]].
    - apply Sum.inl. exact ((Integer.add_zero x)⁻¹ · ap (Integer.add x) e⁻¹%_eq ·
        @Order.cancel SignedRing.ring x y)%_eq.
    - exact (Sum.inr (Sum.inl p)).
    - apply Sum.inr. apply Sum.inr.
      exact (transport (λ t ↦ HProp.carrier (positive t)) (@Order.opposite SignedRing.ring x y) p).
  Defined.
  (* Induct on the equality with zero. The motive can live above
     the equality, independently of the sizes of the sign cases. *)
  Definition nonzero (x : ℤ) (p : positive x) : x = 0 → Zero.
  Proof.
    intro e. revert p. elim e using eq_cod_rect. exact (id Zero).
  Defined.
End IntegerOrder.
