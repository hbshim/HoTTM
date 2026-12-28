# FermatLittleTheorem

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/NumberTheory/FermatLittleTheorem.v)

```text
Require Import HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.
```

## Definitions and results

### euler_theorem

[Line 9](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L9) · definition

```text
∏ (m : N) (nz : unequal m 0) (a : Integer),
coprime a (of_nat m)
→ modular_congruence m (ring_power integer_ring a (totient m nz)) (of_nat 1)
```

### euler_divisibility

[Line 16](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L16) · definition

```text
∏ (m : N) (h : (m > 1)%nat_compare) (a : Integer),
coprime a (of_nat m)
→ divides integer_ring (of_nat m)
    (integer_subtract
       (ring_power integer_ring a (totient m (greater_one_nonzero h)))
       (of_nat 1))
```

### prime_units_nonzero

[Line 24](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L24) · definition

```text
∏ p : N,
natural_prime p
→ Units (residue_ring p) ≃ punctured (CommutativeRing.zero (residue_ring p))
```

### totient_prime

[Line 25](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L25) · definition

```text
∏ (p : N) (pr : natural_prime p), totient p (greater_one_nonzero pr.1) = nat_pred p
```

### fermat_little_nondivisible

[Line 27](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L27) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer,
  (divides integer_ring (of_nat p) a → 0)
  → modular_congruence p (ring_power integer_ring a (nat_pred p)) (of_nat 1)
```

### fermat_little_theorem

[Line 32](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L32) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer, modular_congruence p (ring_power integer_ring a p) a
```

### square_residues_seven

[Line 47](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L47) · definition

```text
∏ x : Residue 7,
((residue_square 7 x = residue_natural 7 0) +
 ((residue_square 7 x = residue_natural 7 1) +
  ((residue_square 7 x = residue_natural 7 2) +
   (residue_square 7 x = residue_natural 7 4))))%type
```

### cube_residues_seven

[Line 62](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L62) · definition

```text
∏ x : Residue 7,
((residue_cube 7 x = residue_natural 7 0) +
 ((residue_cube 7 x = residue_natural 7 1) +
  (residue_cube 7 x = residue_natural 7 6)))%type
```

### square_and_cube_mod_seven

[Line 82](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L82) · definition

```text
∏ m n p : Integer,
m = n ⊗ n
→ m = p ⊗ p ⊗ p
  → ((residue 7 m = residue_natural 7 0) + (residue 7 m = residue_natural 7 1))%type
```

### reduce_nine_to_three

[Line 97](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L97) · definition

```text
Residue 9 → Residue 3
```

### cube_residues_nine

[Line 100](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L100) · definition

```text
∏ x : Residue 9,
((reduce_nine_to_three x = residue_natural 3 0) +
 ((residue_cube 9 x = residue_natural 9 1) +
  (residue_cube 9 x = residue_natural 9 8)))%type
```

### unit_cube_mod_nine

[Line 116](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L116) · definition

```text
∏ a : Integer,
unequal (residue 3 a) (residue_natural 3 0)
→ ((residue_cube 9 (residue 9 a) = residue_natural 9 1) +
   (residue_cube 9 (residue 9 a) = residue_natural 9 8))%type
```

### sum_of_unit_cubes

[Line 120](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L120) · definition

```text
∏ u v w : Residue 9,
((u = residue_natural 9 1) + (u = residue_natural 9 8))%type
→ ((v = residue_natural 9 1) + (v = residue_natural 9 8))%type
  → ((w = residue_natural 9 1) + (w = residue_natural 9 8))%type
    → unequal (residue_add 9 u v) w
```

### fermat_cube_obstruction

[Line 147](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L147) · definition

```text
∏ a b c : Integer,
unequal (residue 3 (a ⊗ b ⊗ c)) (residue_natural 3 0)
→ unequal (a ⊗ a ⊗ a ⊕ b ⊗ b ⊗ b) (c ⊗ c ⊗ c)
```

## Notation in context

[Line 2](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/NumberTheory/FermatLittleTheorem.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
