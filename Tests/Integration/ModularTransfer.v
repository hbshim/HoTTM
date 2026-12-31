(** Native applications of modular reduction and finite tuple representations. *)
From HoTTM.Mathematics Require Import NumberTheory.FermatLittleTheorem BinaryWords Arithmetic.BinaryNaturals.
Local Open Scope nat_scope.

Section FiniteUniverses.
  Universes i j k. Constraint 0 < i, 0 < j, i < k, j < k.
  Example raise_residue_witness (m : Nat@{i}) (nz : unequal m 0) :
    is_finite@{j} (Residue m) := finite_residues m nz.
  Example concrete_ring_above (m : Nat@{i}) : CommutativeRing@{0} := residue_ring m.
  Example independently_finite (A : Type@{i}) (B : Type@{j}) (e : Equiv@{i j k} A B)
    (a : is_finite@{i} A) : is_finite@{j} B := finite_under_equiv e a.
End FiniteUniverses.

(** A split quotient transfers a law about squares in the direction needed
    to deduce a congruence on representatives. *)
Section SquareTransfer.
  Context {X Y : Type} (f : X → Y) (s : RightInverse f)
    (square : X → X) (square' : Y → Y) (preserves : ∏ x, f (square x) = square' (f x)).
  Local Definition reduction_graph := SplitSurj.toParam s.
  Local Definition same_residue (a b : X) := f a = f b.
  Local Definition equal_residues (x y : Y) := x = y.
  Local Definition square_rule a x (r : reduction_graph a x) :
    reduction_graph (square a) (square' x) := (preserves a · ap square' r)%_eq.
  Local Definition congruence_rule a x (r : reduction_graph a x) b y (t : reduction_graph b y) :
    Param01.Rel (same_residue a b) (equal_residues x y) := mkParam01 (λ p : x = y ↦ (r · p · t⁻¹)%_eq).
  Trocq Use reduction_graph square_rule congruence_rule Param10_paths.

  Definition transfer_square_law (h : ∏ z, square' z = z) :
    ∏ a b, a = square b → same_residue a b.
  Proof.
    trocq.
    intros x y p. exact (p · h y)%_eq.
  Defined.
End SquareTransfer.

Section ForwardImage.
  Context {X Y : Type} (f : X → Y) (s : RightInverse f).
  Local Definition quotient_graph := SplitSurj.toParam s.
  Definition quotient_value (a : X) : Y.
  Proof. trocq_relation quotient_graph in a as r. exact r. Defined.
End ForwardImage.

Section Reduction.
  Context (m : ℕ) (nz : unequal m 0).
  Definition reduce_integer := quotient_value (residue m) (residue_section nz).
  Example reduce_integer_computes a : reduce_integer a = residue m a := refl _.

  Example reduce_idempotence (h : ∏ z : Residue m, residue_square m z = z)
    (a b : Integer) (square : a = integer_mul b b) : reduce_integer a = reduce_integer b :=
    transfer_square_law (residue m) (residue_section nz) (λ z ↦ integer_mul z z)
      (residue_square m) (λ _ ↦ refl _) h a b square.
End Reduction.

(* Reduction from Z/9 to Z/3 commutes with cubing, including on an
   arbitrary class. The type is the specialization of the ring-map law. *)
Example reduce_nine_cubes (x : Residue 9) :=
  hom_ring_power (@residue_reduction_hom 3 9 (3,refl _)) x 3.

Section OpenReduction.
  Context (m n : ℕ) (d : natural_divides m n) (x y : Integer).
  Example map_representative :
    RingHom.map (residue_reduction_hom d) (residue n x) = residue m x := refl _.
  Example sum_representative :
    RingHom.preserves_add (residue_reduction_hom d) (residue n x) (residue n y) = refl _ := refl _.
  Example neg_representative :
    RingHom.preserves_neg (residue_reduction_hom d) (residue n x) = refl _ := refl _.
  Example mul_representative :
    RingHom.preserves_mul (residue_reduction_hom d) (residue n x) (residue n y) = refl _ := refl _.
End OpenReduction.

Definition square_seven : Fin 7 → Fin 7.
Proof.
  pose (s := residue_square 7). rewrite (residue_eq_fin 7 succ_ne_zero) in s. exact s.
Defined.
Example square_seven_computes i :
  let e := residue_fin_equiv 7 succ_ne_zero in
  square_seven i = e (residue_square 7 (Equiv.inverse e i)) := refl _.

Example square_cube_integer (a b c : Integer) (s : a = integer_mul b b)
  (k : a = integer_mul (integer_mul c c) c) :
  Sum (reduce_integer 7 succ_ne_zero a = residue_natural 7 0)
      (reduce_integer 7 succ_ne_zero a = residue_natural 7 1) :=
  square_and_cube_mod_seven a b c s k.

Example cube_obstruction (a b c : Integer)
  (h : unequal (reduce_integer 3 succ_ne_zero (integer_mul (integer_mul a b) c)) (residue_natural 3 0)) :
  unequal (integer_add (integer_mul (integer_mul a a) a) (integer_mul (integer_mul b b) b))
    (integer_mul (integer_mul c c) c) := fermat_cube_obstruction a b c h.

Definition write_bit n (i : Fin n) (b : Two) : (∑ k : ℕ, nat_lt k (binary_capacity n)) →
  (∑ k : ℕ, nat_lt k (binary_capacity n)).
Proof.
  pose (set_bit := λ w : finite_tuple Two n ↦ tabulate n (update_entry (tuple_entry n w) i b)).
  rewrite (ua (bounded_word_equiv n)) in set_bit. exact set_bit.
Defined.

Example read_written_bit n i b w :
  tuple_entry n (Equiv.inverse (bounded_word_equiv n) (write_bit n i b w)) i = b.
Proof.
  pose (e := bounded_word_equiv n).
  pose (f := update_entry (tuple_entry n (Equiv.inverse e w)) i b).
  change (tuple_entry n (Equiv.inverse e (e (tabulate n f))) i = b).
  rewrite <- (Equiv.unit e (tabulate n f)). rewrite (entry_tabulate n f i). apply updated_entry.
Defined.

Example constant_tuple_append {A : Type} (x : A) (m n : ℕ) (i : Fin (m+n)) :
  tuple_entry (m+n) (tabulate (m+n) (append_entries (λ _ : Fin m ↦ x) (λ _ : Fin n ↦ x))) i = x :=
  (entry_tabulate _ _ i · append_constant_entries m n x i)%_eq.

Section Octets.
  Example octet_index_type : finite_tuple Two 8 = Fin 256 := ua (little_endian_word_indices 8).
  Local Definition low_bit : finite_tuple Two 8 :=
    (Two.one,(Two.zero,(Two.zero,(Two.zero,(Two.zero,(Two.zero,(Two.zero,(Two.zero,One.pt)))))))).
  Example first_bit_has_weight_one : fin_value (little_endian_word_indices 8 low_bit) = 1 := refl _.
  Example first_bit_has_weight_128 : fin_value (binary_word_indices 8 low_bit) = 128 := refl _.
End Octets.
