# FermatLittleTheorem

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v)

```text
Require Import HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.
```

## Definitions and results

### euler_theorem

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L10) · definition

```text
∏ (m : N) (nz : unequal m 0) (a : Integer),
coprime a (of_nat m)
→ modular_congruence m (ring_power integer_ring a (totient m nz)) (of_nat 1)
```

### euler_divisibility

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L17) · definition

```text
∏ (m : N) (h : (m > 1)%nat_compare) (a : Integer),
coprime a (of_nat m)
→ divides integer_ring (of_nat m)
    (integer_subtract
       (ring_power integer_ring a (totient m (greater_one_nonzero h)))
       (of_nat 1))
```

### prime_units_nonzero

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L25) · definition

```text
∏ p : N,
natural_prime p
→ Units (residue_ring p) ≃ punctured (CommutativeRing.zero (residue_ring p))
```

### totient_prime

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L26) · definition

```text
∏ (p : N) (pr : natural_prime p), totient p (greater_one_nonzero pr.1) = nat_pred p
```

### fermat_little_nondivisible

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L29) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer,
  (divides integer_ring (of_nat p) a → 0)
  → modular_congruence p (ring_power integer_ring a (nat_pred p)) (of_nat 1)
```

### fermat_little_theorem

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L35) · definition

```text
∏ p : N,
natural_prime p
→ ∏ a : Integer, modular_congruence p (ring_power integer_ring a p) a
```

### square_residues_seven

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L50) · definition

```text
∏ x : Residue 7,
((residue_square 7 x = residue_natural 7 0) +
 ((residue_square 7 x = residue_natural 7 1) +
  ((residue_square 7 x = residue_natural 7 2) +
   (residue_square 7 x = residue_natural 7 4))))%type
```

### cube_residues_seven

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L65) · definition

```text
∏ x : Residue 7,
((residue_cube 7 x = residue_natural 7 0) +
 ((residue_cube 7 x = residue_natural 7 1) +
  (residue_cube 7 x = residue_natural 7 6)))%type
```

### square_and_cube_mod_seven

[Line 85](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L85) · definition

```text
∏ m n p : Integer,
m = n ⊗ n
→ m = p ⊗ p ⊗ p
  → ((residue 7 m = residue_natural 7 0) + (residue 7 m = residue_natural 7 1))%type
```

### reduce_nine_to_three

[Line 100](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L100) · definition

```text
Residue 9 → Residue 3
```

### cube_residues_nine

[Line 103](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L103) · definition

```text
∏ x : Residue 9,
((reduce_nine_to_three x = residue_natural 3 0) +
 ((residue_cube 9 x = residue_natural 9 1) +
  (residue_cube 9 x = residue_natural 9 8)))%type
```

### unit_cube_mod_nine

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L119) · definition

```text
∏ a : Integer,
unequal (residue 3 a) (residue_natural 3 0)
→ ((residue_cube 9 (residue 9 a) = residue_natural 9 1) +
   (residue_cube 9 (residue 9 a) = residue_natural 9 8))%type
```

### sum_of_unit_cubes

[Line 123](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L123) · definition

```text
∏ u v w : Residue 9,
((u = residue_natural 9 1) + (u = residue_natural 9 8))%type
→ ((v = residue_natural 9 1) + (v = residue_natural 9 8))%type
  → ((w = residue_natural 9 1) + (w = residue_natural 9 8))%type
    → unequal (residue_add 9 u v) w
```

### fermat_cube_obstruction

[Line 151](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L151) · definition

```text
∏ a b c : Integer,
unequal (residue 3 (a ⊗ b ⊗ c)) (residue_natural 3 0)
→ unequal (a ⊗ a ⊗ a ⊕ b ⊗ b ⊗ b) (c ⊗ c ⊗ c)
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberTheory/FermatLittleTheorem.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
