(** Proofs comparing the signed integers with HoTTM's formal differences.
    Neither the arithmetic nor the division algorithm imports this file. *)
From HoTTM.Mathematics.Arithmetic Require Export Integers.
From HoTTM.Mathematics.Arithmetic Require Import FormalDifferences.

Local Open Scope nat_scope.
Local Open Scope integer_scope.
Local Open Scope formal_difference_scope.

Module Comparison.
  (** The old nonnegative branch splits into zero and strictly positive.
      Both negative branches store the predecessor of the magnitude. *)
  Definition encode (x : ℤ) : SignedMagnitude.
  Proof.
    destruct x as [|[n|n]].
    - exact (nonnegative 0).
    - exact (nonnegative (Nat.succ n)).
    - exact (negative n).
  Defined.

  Definition decode : SignedMagnitude → ℤ :=
    SignedMagnitude_rect (λ _ ↦ ℤ) Integer.of_nat
      (λ n ↦ Integer.signed (Integer.negative n)).

  Definition decode_encode (x : ℤ) : decode (encode x) = x.
  Proof. destruct x as [|[n|n]]. all: exact (refl _). Defined.

  Definition encode_decode (s : SignedMagnitude) : encode (decode s) = s.
  Proof. destruct s as [[|n]|n]. all: exact (refl _). Defined.

  (** @math [5.1.20] Read a signed integer as a formal difference. *)
  Definition value (x : ℤ) := signed_value (encode x).
  Definition normalize (z : FormalDifferences.Integer) := decode (integer_normal_form z).1.

  Definition injective {x y : ℤ} (p : value x = value y) : x = y :=
    ((decode_encode x)⁻¹ · ap decode (signed_injective _ _ p) · decode_encode y)%_eq.

  Definition value_normalize (z : FormalDifferences.Integer) : value (normalize z) = z :=
    (ap signed_value (encode_decode (integer_normal_form z).1) ·
      (integer_normal_form z).2)%_eq.

  (** @math [5.1.30] Normalization gives the inverse map. *)
  Definition equivalence : ℤ ≃ FormalDifferences.Integer.
  Proof.
    equiv_from_qinv.
    exact (QuasiInvertibleMap.literal {| map := value; inverse := normalize;
      unit := λ x ↦ injective (value_normalize (value x))⁻¹%_eq;
      counit := value_normalize |}).
  Defined.

  Definition carrier_set : is_set ℤ :=
    λ x y p q ↦ equiv_injective (equiv_ap_equiv equivalence x y) (integer_set _ _ _ _).

  Definition value_of_nat (n : ℕ) : value (Integer.of_nat n) = of_nat n.
  Proof. destruct n. all: exact (refl _). Defined.

  Definition value_neg (x : ℤ) : value (-x) = integer_neg (value x).
  Proof. destruct x as [|[n|n]]. all: exact (refl _). Defined.

  Definition absolute_value (x : ℤ) : absolute (value x) = Integer.magnitude x.
  Proof. destruct x as [|[n|n]]. all: exact (abs_signed _). Defined.

  Definition value_difference (m n : ℕ) :
    value (Integer.difference m n) = difference m n.
  Proof.
    revert n. elim m.
    - intros [|n]. all: exact (refl _).
    - intros k ih [|n].
      + exact (refl _).
      + exact (ih n · @Quotient.cocone Difference balanced (k,n)
                  (Nat.succ k,Nat.succ n) (add_succ k n))%_eq.
  Defined.

  Local Definition opposite_signs (m n : ℕ) :
    value (Integer.difference m n) =
    of_nat (Nat.succ m) ⊕ integer_neg (of_nat (Nat.succ n)) :=
    (value_difference (Nat.succ m) (Nat.succ n) ·
      ap (λ k ↦ difference k (Nat.succ n)) (add_zero (Nat.succ m))⁻¹%_eq)%_eq.

  Definition value_add (x y : ℤ) : value (x + y) = value x ⊕ value y.
  Proof.
    destruct x as [|a].
    - exact ((integer_add_zero (value y))⁻¹ ·
        integer_add_comm (value y) (of_nat 0))%_eq.
    - destruct y as [|b].
      + exact (integer_add_zero _)⁻¹%_eq.
      + destruct a as [m|m], b as [n|n].
        * exact (refl _).
        * exact (opposite_signs m n).
        * exact (opposite_signs n m · integer_add_comm _ _)%_eq.
        * exact (refl _).
  Defined.

  (** The numeral bridge accumulates products by tail recursion.
      The formal-difference file uses ordinary primitive recursion. *)
  Local Definition tail_add (m n : ℕ) : RocqNumberBridge.tail_add m n = (m + n)%nat.
  Proof.
    revert n. elim m.
    - intro n. exact (refl _).
    - intros k ih n. exact (ih (Nat.succ n) · add_succ k n)%_eq.
  Defined.

  Local Definition accumulate (m n r : ℕ) :
    RocqNumberBridge.tail_addmul r m n = (nat_mul m n + r)%nat.
  Proof.
    revert r. elim m.
    - intro r. exact (refl _).
    - intros k ih r.
      refine '(ih (RocqNumberBridge.tail_add n r) · _)%_eq.
      rewrite (tail_add n r).
      exact (add_swap (nat_mul k n) n r · (add_assoc n (nat_mul k n) r)⁻¹)%_eq.
  Defined.

  Definition tail_mul (m n : ℕ) : RocqNumberBridge.tail_mul m n = nat_mul m n :=
    (accumulate m n 0 · add_zero _)%_eq.

  Local Definition positive_product (m n : ℕ) :
    value (Integer.of_nat (RocqNumberBridge.tail_mul m n)) = of_nat m ⊗ of_nat n :=
    (value_of_nat _ · ap of_nat (tail_mul m n) · of_nat_mul m n)%_eq.

  (** @math [5.1.40] Normalization and multiplication agree across the two presentations. *)
  Definition value_mul (x y : ℤ) : value (x * y) = value x ⊗ value y.
  Proof.
    destruct x as [|a].
    - exact ((integer_mul_zero (value y))⁻¹ · integer_mul_comm _ _)%_eq.
    - destruct y as [|b].
      + exact (integer_mul_zero _)⁻¹%_eq.
      + destruct a as [m|m], b as [n|n].
        * exact (positive_product (Nat.succ m) (Nat.succ n)).
        * exact (value_neg _ · ap integer_neg (positive_product (Nat.succ m) (Nat.succ n)) ·
                 (mul_neg _ _)⁻¹)%_eq.
        * exact (value_neg _ · ap integer_neg (positive_product (Nat.succ m) (Nat.succ n)) ·
                 (neg_mul _ _)⁻¹)%_eq.
        * pose (u := of_nat (Nat.succ m)). pose (v := of_nat (Nat.succ n)).
          exact (positive_product (Nat.succ m) (Nat.succ n) · (neg_neg (u ⊗ v))⁻¹ ·
                 ap integer_neg (mul_neg u v)⁻¹%_eq · (neg_mul u (integer_neg v))⁻¹)%_eq.
  Defined.

  (** Use one graph for the concrete Set instance, including the dependent
      witnesses. The maps reduce to [value] and [normalize]. Leave the
      operation rules polymorphic so each occurrence in distributivity
      can instantiate the old operation independently. *)
  Monomorphic Definition graph := equiv_to_param equivalence.
  Monomorphic Definition reverse := Param44_sym _ _ graph.
  Monomorphic Definition empty_graph := mkParam10 (id Zero).

  Definition add_graph x u (p : graph x u) y v (q : graph y v) :
    graph (x + y) (u ⊕ v) :=
    (value_add x y · ap (λ t ↦ t ⊕ value y) p · ap (integer_add u) q)%_eq.
  Definition mul_graph x u (p : graph x u) y v (q : graph y v) :
    graph (x * y) (u ⊗ v) :=
    (value_mul x y · ap (λ t ↦ t ⊗ value y) p · ap (integer_mul u) q)%_eq.

  (** Trocq registers heads. Give the applied constant [of_nat 0] a name. *)
  Monomorphic Definition old_zero := of_nat 0.
  Monomorphic Definition zero_graph : graph Integer.zero old_zero := refl _.
End Comparison.

Module SignedRing.
  Import Comparison.
  Trocq Use graph add_graph mul_graph zero_graph empty_graph.
  Trocq Weakenings graph empty_graph.
  (** State each law on the signed operations before packaging it. This
      gives Trocq matching carrier instances at the binders and operands.
      Keep the elementary zero and inverse proofs used by polynomials. *)
  Local Monomorphic Definition add_comm : ∏ x y : ℤ, x + y = y + x.
  Proof. trocq. exact integer_add_comm. Defined.

  Local Monomorphic Definition add_assoc : ∏ x y z : ℤ, (x + y) + z = x + (y + z).
  Proof. trocq. exact integer_add_assoc. Defined.

  Local Monomorphic Definition mul_comm : ∏ x y : ℤ, x * y = y * x.
  Proof. trocq. exact integer_mul_comm. Defined.

  Local Monomorphic Definition mul_assoc : ∏ x y z : ℤ, (x * y) * z = x * (y * z).
  Proof. trocq. exact integer_mul_assoc. Defined.

  Local Monomorphic Definition distrib : ∏ x y z : ℤ, x * (y + z) = x * y + x * z.
  Proof. trocq. exact integer_distrib. Defined.

  Monomorphic Definition ring : CommutativeRing@{0}.
  Proof.
    refine '(CommutativeRing.literal
      {| carrier := ℤ;
         carrier_set := carrier_set;
         zero := 0;
         one := 1;
         add := Integer.add;
         neg := Integer.neg;
         mul := Integer.mul;
         add_comm := add_comm;
         add_assoc := add_assoc;
         add_zero := Integer.add_zero;
         add_neg := Integer.sub_self;
         mul_comm := mul_comm;
         mul_assoc := mul_assoc;
         mul_one := _;
         distrib := distrib |}).
    (* One compatibility path suffices, with no registration for one. *)
    intro x. apply injective. exact (value_mul x 1 · integer_mul_one (value x))%_eq.
  Defined.

  (** Trocq handles the contravariant equality in the nonzero premise.
      For nontriviality take magnitudes directly, since one and zero
      have distinct natural magnitudes. *)
  Local Monomorphic Definition cancel : ∏ a : ℤ, (a = Integer.zero → Zero) →
    ∏ x y, a * x = a * y → x = y.
  Proof. trocq. exact integer_cancel. Defined.

  Definition domain : IntegralDomainStructure ring :=
    @IntegralDomainStructure.literal ring
      {| nontrivial := λ p ↦ succ_ne_zero (ap Integer.magnitude p);
         cancel := cancel |}.

  (** The mixed-carrier transfer also works with a second graph on ℕ.
      These four rewrites checked faster and need no product registration. *)
  Definition magnitude_mul (a b : ℤ) :
    Integer.magnitude (a * b) = nat_mul (Integer.magnitude a) (Integer.magnitude b).
  Proof.
    rewrite <- (absolute_value (a * b)). rewrite (value_mul a b).
    rewrite <- (absolute_value a). rewrite <- (absolute_value b).
    exact (abs_mul _ _).
  Defined.

  (** A nonzero sign exposes a successor, so [mul_succ] gives the
      difference witnessing the inequality directly. *)
  Definition nondecrease (a b : ℤ) (nz : b = 0 → Zero) :
    nat_le (Integer.magnitude a) (Integer.magnitude (a * b)).
  Proof.
    rewrite (magnitude_mul a b). destruct b as [|s].
    - exact (initial_to _ (nz (refl _))).
    - destruct s as [d|d].
      all: exact (nat_mul (Integer.magnitude a) d, (mul_succ (Integer.magnitude a) d)⁻¹%_eq).
  Defined.
End SignedRing.
