From HoTTM.Mathematics Require Export Arithmetic.PrimeResidues.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Local Opaque integer_add integer_neg integer_mul absolute.

(** @math [4.3.40] $a^{\varphi(m)}\equiv1\pmod m$ for $m>0$ and $(a,m)=1$. *)
Theorem euler_theorem (m : ℕ) (nz : unequal m 0) (a : Integer) (h : coprime a (of_nat m)) :
  modular_congruence m (ring_power integer_ring a (totient m nz)) (of_nat 1).
Proof.
  exact ((residue_effective m nz (ring_power integer_ring a (totient m nz)) (of_nat 1)).1
    (residue_power m a _ · unit_power_cardinal (residue_ring m) (finite_residues m nz) _
      ((residue_unit_coprime m nz a).2 h))%_eq).
Defined.
Definition euler_divisibility (m : ℕ) (h : nat_lt 1 m) (a : Integer) (cop : coprime a (of_nat m)) :
  divides integer_ring (of_nat@{_ 0} m) (integer_subtract@{_ 0}
    (ring_power integer_ring a (totient m (NaturalArithmetic.greater_one_nonzero h))) (of_nat 1)) :=
  euler_theorem m _ a cop.

Section Fermat.
  Context (p : ℕ) (pr : natural_prime p).
  Let nz : unequal p 0 := NaturalArithmetic.greater_one_nonzero pr.1.
  Definition prime_units_nonzero := field_units_nonzero (prime_residue_field p pr).
  Theorem totient_prime : totient p nz=nat_pred p.
  Proof. exact (ap nat_pred (field_cardinal_units (prime_residue_field p pr) (finite_residues p nz)))⁻¹%_eq. Defined.
  (** @math [4.4.10] $p\nmid a$ gives $a^{p-1}\equiv1\pmod p$ for prime $p$. *)
  Theorem fermat_little_nondivisible (a : Integer) (h : divides integer_ring (of_nat p) a → Zero) :
    modular_congruence p (ring_power integer_ring a (nat_pred p)) (of_nat 1).
  Proof.
    rewrite <- totient_prime. exact (euler_theorem p nz a (prime_coprime p pr a h)).
  Defined.
  (** @math [4.4.20] $a^p\equiv a\pmod p$ for every integer $a$, including multiples of $p$. *)
  Theorem fermat_little_theorem (a : Integer) : modular_congruence p (ring_power integer_ring a p) a.
  Proof.
    exact ((residue_effective p nz _ _).1
      (residue_power p a p · finite_field_power (prime_residue_field p pr) (finite_residues p nz) (residue p a))%_eq).
    Specialize Proof Universes 2000000.
  Defined.
End Fermat.

Local Transparent integer_add integer_neg integer_mul absolute.

(* Expose the cases of a concrete Fin n in their numerical order. *)
Local Ltac2 rec finite_cases () :=
  first [ exact (λ i ↦ disprove (Nat.fin_empty i))
        | refine '(NaturalArithmetic.fin_cases _ _ _);
          Control.focus 2 2 finite_cases ].

Definition square_residues_seven (x : Residue 7) :
  Sum (residue_square 7 x = residue_natural 7 0)
    (Sum (residue_square 7 x = residue_natural 7 1)
      (Sum (residue_square 7 x = residue_natural 7 2) (residue_square 7 x = residue_natural 7 4))).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (square_remainder 7 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (square_remainder 7 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (Sum.inr (square_remainder 7 2 0 4 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inl (square_remainder 7 3 1 2 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inl (square_remainder 7 4 2 2 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inr (square_remainder 7 5 3 4 (refl _))))).
  - exact (Sum.inr (Sum.inl (square_remainder 7 6 5 1 (refl _)))).
Defined.

Definition cube_residues_seven (x : Residue 7) :
  Sum (residue_cube 7 x = residue_natural 7 0)
    (Sum (residue_cube 7 x = residue_natural 7 1) (residue_cube 7 x = residue_natural 7 6)).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (cube_remainder 7 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 2 1 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 3 3 6 (refl _)))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 4 9 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 5 17 6 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 6 30 6 (refl _)))).
Defined.

(* Distinct bounded numerals determine distinct residue classes. *)
Local Ltac2 separate_with inj r s p dr ds :=
  let h := open_constr:($inj $r $s ($dr, refl _) ($ds, refl _) $p) in
  let rec cancel h := first [ exact (disprove (succ_ne_zero $h)) |
    exact (disprove (succ_ne_zero (Eq.inv $h))) | cancel constr:(ap nat_pred $h) ] in cancel h.

Local Ltac2 distinct_residues m r s p dr ds :=
  separate_with constr:(@bounded_residue_injective $m succ_ne_zero) r s p dr ds.

Theorem square_and_cube_mod_seven (m n p : Integer) (s : m = n ⊗ n) (c : m = (p ⊗ p) ⊗ p) :
  Sum (residue 7 m = residue_natural 7 0) (residue 7 m = residue_natural 7 1).
Proof.
  pose (hs := ap (residue 7) s). pose (hc := ap (residue 7) c).
  destruct (square_residues_seven (residue 7 n)) as [z|[o|t]].
  - exact (Sum.inl (hs · z)%_eq).
  - exact (Sum.inr (hs · o)%_eq).
  - destruct (cube_residues_seven (residue 7 p)) as [z|[o|six]].
    + exact (Sum.inl (hc · z)%_eq).
    + exact (Sum.inr (hc · o)%_eq).
    + destruct t as [two|four].
      * distinct_residues constr:(7) constr:(2) constr:(6) constr:(((hs · two)⁻¹ · hc · six)%_eq) constr:(4) constr:(0).
      * distinct_residues constr:(7) constr:(4) constr:(6) constr:(((hs · four)⁻¹ · hc · six)%_eq) constr:(2) constr:(0).
Defined.
(** Cubes modulo nine of integers prime to three have residues 1 or 8. *)
Definition reduce_nine_to_three : Residue 9 → Residue 3 :=
  @residue_reduction 3 9 (3,refl _).

Definition cube_residues_nine (x : Residue 9) :
  Sum (reduce_nine_to_three x = residue_natural 3 0)
    (Sum (residue_cube 9 x = residue_natural 9 1) (residue_cube 9 x = residue_natural 9 8)).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (residue_remainder 3 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 2 0 8 (refl _)))).
  - exact (Sum.inl (residue_remainder 3 3 1 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 4 7 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 5 13 8 (refl _)))).
  - exact (Sum.inl (residue_remainder 3 6 2 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 7 38 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 8 56 8 (refl _)))).
Defined.

Definition unit_cube_mod_nine (a : Integer) (nonzero_class : unequal (residue 3 a) (residue_natural 3 0)) :
  Sum (residue_cube 9 (residue 9 a) = residue_natural 9 1) (residue_cube 9 (residue 9 a) = residue_natural 9 8).
Proof. destruct (cube_residues_nine (residue 9 a)) as [zero|h] > [exact (disprove (nonzero_class zero)) | exact h]. Defined.

Local Lemma sum_of_unit_cubes@{i j +} (u v w : Residue 9)
  (a : Sum (u = residue_natural 9 1) (u = residue_natural 9 8))
  (b : Sum (v = residue_natural 9 1) (v = residue_natural 9 8))
  (c : Sum (w = residue_natural 9 1) (w = residue_natural 9 8)) :
  unequal (residue_add 9 u v) w.
Proof.
  (* Preserve the independent of_nat instances of the two alternatives
     for w before sharing the injection across all eight cases. *)
  change (Sum (w = residue 9 (of_nat@{0 i} 1)) (w = residue 9 (of_nat@{0 j} 8))) in c.
  pose (inj := @bounded_residue_injective 9 succ_ne_zero).
  destruct a as [a|a]; destruct b as [b|b]; destruct c as [c|c].
  all: intro h.
  all: pose (k := ((ap (λ z ↦ residue_add 9 z v) a · ap (residue_add 9 _) b)⁻¹ · h · c)%_eq).
  - separate_with constr:(inj) constr:(2) constr:(1)
      constr:(((sum_remainder 9 1 1 0 2 (refl _))⁻¹ · k)%_eq) constr:(6) constr:(7).
  - separate_with constr:(inj) constr:(2) constr:(8)
      constr:(((sum_remainder 9 1 1 0 2 (refl _))⁻¹ · k)%_eq) constr:(6) constr:(0).
  - separate_with constr:(inj) constr:(0) constr:(1)
      constr:(((sum_remainder 9 1 8 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(7).
  - separate_with constr:(inj) constr:(0) constr:(8)
      constr:(((sum_remainder 9 1 8 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(0).
  - separate_with constr:(inj) constr:(0) constr:(1)
      constr:(((sum_remainder 9 8 1 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(7).
  - separate_with constr:(inj) constr:(0) constr:(8)
      constr:(((sum_remainder 9 8 1 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(0).
  - separate_with constr:(inj) constr:(7) constr:(1)
      constr:(((sum_remainder 9 8 8 1 7 (refl _))⁻¹ · k)%_eq) constr:(1) constr:(7).
  - separate_with constr:(inj) constr:(7) constr:(8)
      constr:(((sum_remainder 9 8 8 1 7 (refl _))⁻¹ · k)%_eq) constr:(1) constr:(0).
Defined.

(** @math [4.4.30] $a^3+b^3=c^3$ is impossible when $3\nmid abc$. *)
Theorem fermat_cube_obstruction (a b c : Integer)
  (nonzero : unequal (residue 3 ((a ⊗ b) ⊗ c)) (residue_natural 3 0)) :
  unequal (((a ⊗ a) ⊗ a) ⊕ ((b ⊗ b) ⊗ b)) ((c ⊗ c) ⊗ c).
Proof.
  assert (za : unequal (residue 3 a) (residue_natural 3 0)).
  { intro h. exact (nonzero (zero_residue_product 3 _ c (zero_residue_product 3 a b h))). }
  assert (zb : unequal (residue 3 b) (residue_natural 3 0)).
  { intro h. apply nonzero. apply (zero_residue_product 3 _ c).
    exact (ap (residue 3) (integer_mul_comm a b) · zero_residue_product 3 b a h)%_eq. }
  assert (zc : unequal (residue 3 c) (residue_natural 3 0)).
  { intro h. exact (nonzero (ap (residue 3) (integer_mul_comm _ c) · zero_residue_product 3 c _ h)%_eq). }
  intro p. exact (sum_of_unit_cubes _ _ _ (unit_cube_mod_nine a za)
    (unit_cube_mod_nine b zb) (unit_cube_mod_nine c zc) (ap (residue 9) p)).
Defined.
