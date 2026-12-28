# Residues

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Residues.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Residues.
```

## Definitions and results

### integer_subtract

[Line 11](../../../Mathematics/Arithmetic/Residues.v#L11) · definition

```text
Integer → Integer → Integer
```

### modular_congruence

[Line 12](../../../Mathematics/Arithmetic/Residues.v#L12) · definition

```text
N → Integer → Integer → Type
```

### multiple_shift

[Line 13](../../../Mathematics/Arithmetic/Residues.v#L13) · definition

```text
N → Integer → Integer → Type
```

### add_subtract

[Line 14](../../../Mathematics/Arithmetic/Residues.v#L14) · definition

```text
∏ a b : Integer, b ⊕ integer_subtract a b = a
```

### congruence_shift

[Line 16](../../../Mathematics/Arithmetic/Residues.v#L16) · definition

```text
∏ (m : N) (a b : Integer), modular_congruence m a b ↔ multiple_shift m a b
```

### reverse_shift

[Line 23](../../../Mathematics/Arithmetic/Residues.v#L23) · definition

```text
∏ (m : N) (a b k : Integer),
a = b ⊕ of_nat m ⊗ k → b = a ⊕ of_nat m ⊗ integer_neg k
```

### modular_refl

[Line 29](../../../Mathematics/Arithmetic/Residues.v#L29) · definition

```text
∏ (m : N) (a : Integer), modular_congruence m a a
```

### modular_sym

[Line 32](../../../Mathematics/Arithmetic/Residues.v#L32) · definition

```text
∏ (m : N) (a b : Integer), modular_congruence m a b → modular_congruence m b a
```

### modular_trans

[Line 34](../../../Mathematics/Arithmetic/Residues.v#L34) · definition

```text
∏ (m : N) (a b c : Integer),
modular_congruence m a b → modular_congruence m b c → modular_congruence m a c
```

### nonzero_embedding

[Line 42](../../../Mathematics/Arithmetic/Residues.v#L42) · definition

```text
∏ {m : N}, unequal m 0 → unequal (of_nat m) (of_nat 0)
```

### multiple_is_prop

[Line 44](../../../Mathematics/Arithmetic/Residues.v#L44) · definition

```text
∏ m a : Integer, unequal m (of_nat 0) → is_prop (divides integer_ring m a)
```

### congruence_prop

[Line 47](../../../Mathematics/Arithmetic/Residues.v#L47) · definition

```text
∏ m : N, unequal m 0 → Integer → Integer → HProp
```

### congruence_laws

[Line 49](../../../Mathematics/Arithmetic/Residues.v#L49) · definition

```text
∏ m : N, EquivalenceRelation.relation_pred (modular_congruence m)
```

### Residue

[Line 51](../../../Mathematics/Arithmetic/Residues.v#L51) · definition

```text
N → Set
```

### residue

[Line 52](../../../Mathematics/Arithmetic/Residues.v#L52) · definition

```text
∏ m : N, Integer → Residue m
```

### residue_effective

[Line 53](../../../Mathematics/Arithmetic/Residues.v#L53) · definition

```text
∏ m : N,
unequal m 0 → ∏ a b : Integer, residue m a = residue m b ↔ modular_congruence m a b
```

### add_respects_congruence

[Line 57](../../../Mathematics/Arithmetic/Residues.v#L57) · definition

```text
∏ (m : N) (a b : Integer),
modular_congruence m a b → ∏ c : Integer, modular_congruence m (a ⊕ c) (b ⊕ c)
```

### mul_respects_congruence

[Line 63](../../../Mathematics/Arithmetic/Residues.v#L63) · definition

```text
∏ (m : N) (a b : Integer),
modular_congruence m a b → ∏ c : Integer, modular_congruence m (a ⊗ c) (b ⊗ c)
```

### commuted_congruence

[Line 69](../../../Mathematics/Arithmetic/Residues.v#L69) · definition

```text
∏ (m : N) (op : Integer → Integer → Integer),
(∏ x y : Integer, op x y = op y x)
→ (∏ a b : Integer,
   modular_congruence m a b → ∏ c : Integer, modular_congruence m (op a c) (op b c))
  → ∏ c a b : Integer,
    modular_congruence m a b → modular_congruence m (op c a) (op c b)
```

### neg_as_product

[Line 73](../../../Mathematics/Arithmetic/Residues.v#L73) · definition

```text
∏ x : Integer, integer_neg x = x ⊗ integer_neg (of_nat 1)
```

### neg_respects_congruence

[Line 75](../../../Mathematics/Arithmetic/Residues.v#L75) · definition

```text
∏ (m : N) (a b : Integer),
modular_congruence m a b → modular_congruence m (integer_neg a) (integer_neg b)
```

### residue_add

[Line 79](../../../Mathematics/Arithmetic/Residues.v#L79) · definition

```text
∏ m : N, Residue m → Residue m → Residue m
```

### residue_mul

[Line 82](../../../Mathematics/Arithmetic/Residues.v#L82) · definition

```text
∏ m : N, Residue m → Residue m → Residue m
```

### residue_neg

[Line 85](../../../Mathematics/Arithmetic/Residues.v#L85) · definition

```text
∏ m : N, Residue m → Residue m
```

### law1

[Line 92](../../../Mathematics/Arithmetic/Residues.v#L92) · definition

```text
∏ (m : N) (f g : Residue m → Residue m),
(∏ x : Integer, f (residue m x) = g (residue m x)) → ∏ x : Residue m, f x = g x
```

### law2

[Line 94](../../../Mathematics/Arithmetic/Residues.v#L94) · definition

```text
∏ (m : N) (f g : Residue m → Residue m → Residue m),
(∏ x y : Integer, f (residue m x) (residue m y) = g (residue m x) (residue m y))
→ ∏ x y : Residue m, f x y = g x y
```

### law3

[Line 96](../../../Mathematics/Arithmetic/Residues.v#L96) · definition

```text
∏ (m : N) (f g : Residue m → Residue m → Residue m → Residue m),
(∏ x y z : Integer,
 f (residue m x) (residue m y) (residue m z) =
 g (residue m x) (residue m y) (residue m z))
→ ∏ x y z : Residue m, f x y z = g x y z
```

### residue_ring

[Line 101](../../../Mathematics/Arithmetic/Residues.v#L101) · definition

```text
N → CommutativeRing
```

### positive_shift_impossible

[Line 130](../../../Mathematics/Arithmetic/Residues.v#L130) · definition

```text
∏ m r s t : N,
(m > r)%nat_compare → of_nat r = of_nat s ⊕ of_nat m ⊗ of_nat (Nat.succ t) → 0
```

### bounded_residue_unique

[Line 138](../../../Mathematics/Arithmetic/Residues.v#L138) · definition

```text
∏ m r s : N,
(m > r)%nat_compare
→ (m > s)%nat_compare → modular_congruence m (of_nat r) (of_nat s) → r = s
```

### standard_remainder

[Line 158](../../../Mathematics/Arithmetic/Residues.v#L158) · definition

```text
∏ m : N,
unequal m 0
→ ∏ a : Integer, ∑ r : N, (m > r)%nat_compare × modular_congruence m a (of_nat r)
```

### remainder_invariant

[Line 165](../../../Mathematics/Arithmetic/Residues.v#L165) · definition

```text
∏ (m : N) (nz : unequal m 0) (a b : Integer),
modular_congruence m a b
→ (standard_remainder m nz a).1 = (standard_remainder m nz b).1
```

### residue_index

[Line 170](../../../Mathematics/Arithmetic/Residues.v#L170) · definition

```text
∏ m : N, unequal m 0 → Residue m → Fin m
```

### residue_fin_equiv

[Line 175](../../../Mathematics/Arithmetic/Residues.v#L175) · definition

```text
∏ m : N, unequal m 0 → Residue m ≃ Fin m
```

### finite_residues

[Line 185](../../../Mathematics/Arithmetic/Residues.v#L185) · definition

```text
∏ m : N, unequal m 0 → is_finite (Residue m)
```

### residue_cardinal

[Line 186](../../../Mathematics/Arithmetic/Residues.v#L186) · definition

```text
∏ (m : N) (nz : unequal m 0), cardinal (finite_residues m nz) = m
```

### residue_eq_fin

[Line 191](../../../Mathematics/Arithmetic/Residues.v#L191) · definition

```text
∏ m : N, unequal m 0 → Residue m = Fin m
```

### residue_decides_equality

[Line 194](../../../Mathematics/Arithmetic/Residues.v#L194) · definition

```text
∏ m : N, unequal m 0 → equality_decision (Residue m)
```

### standard_representative

[Line 197](../../../Mathematics/Arithmetic/Residues.v#L197) · definition

```text
∏ m : N,
unequal m 0
→ ∏ q : Residue m,
  ∑ r : N,
  (m > r)%nat_compare
  × ((residue m (of_nat r) = q)
     × (∏ s : N, (m > s)%nat_compare → residue m (of_nat s) = q → r = s))
```

### residue_hom

[Line 207](../../../Mathematics/Arithmetic/Residues.v#L207) · definition

```text
∏ m : N, RingHom integer_ring (residue_ring m)
```

### residue_power

[Line 216](../../../Mathematics/Arithmetic/Residues.v#L216) · definition

```text
∏ (m : N) (a : Integer) (n : N),
residue_hom m (ring_power integer_ring a n) =
ring_power (residue_ring m) (residue_hom m a) n
```

### mod_zero_iff

[Line 218](../../../Mathematics/Arithmetic/Residues.v#L218) · definition

```text
∏ m : N,
unequal m 0
→ ∏ a : Integer,
  residue m a = residue m (of_nat 0) ↔ divides integer_ring (of_nat m) a
```

### natural_numerals_compute

[Line 231](../../../Mathematics/Arithmetic/Residues.v#L231) · definition

```text
(2 : N) = 2
```

### specified_cardinal_computes

[Line 232](../../../Mathematics/Arithmetic/Residues.v#L232) · definition

```text
cardinal (ptr (3, id_equiv (Fin 3)) : is_finite (Fin 3)) = 3
```

### additive_power_computes

[Line 233](../../../Mathematics/Arithmetic/Residues.v#L233) · definition

```text
group_power (additive_group integer_ring) (of_nat 3) 4 = of_nat 12
```

### quotient_product_computes

[Line 234](../../../Mathematics/Arithmetic/Residues.v#L234) · definition

```text
∏ (m : N) (a b : Integer),
residue_mul m (residue m a) (residue m b) = residue m (a ⊗ b)
```

### negative_remainder_computes

[Line 236](../../../Mathematics/Arithmetic/Residues.v#L236) · definition

```text
fin_value
  (residue_index 5 (λ p : 5 = 0 ↦ succ_ne_zero p)
     (residue 5 (integer_neg (of_nat 17)))) =
3
```

### negative_residue_mod_five

[Line 238](../../../Mathematics/Arithmetic/Residues.v#L238) · definition

```text
residue 5 (integer_neg (of_nat 17)) = residue 5 (of_nat 3)
```

### two_to_the_fourth_mod_five

[Line 240](../../../Mathematics/Arithmetic/Residues.v#L240) · definition

```text
modular_congruence 5 (ring_power integer_ring (of_nat 2) 4) (of_nat 1)
```

### residue_natural

[Line 246](../../../Mathematics/Arithmetic/Residues.v#L246) · definition

```text
∏ m : N, N → Residue m
```

### residue_representatives

[Line 248](../../../Mathematics/Arithmetic/Residues.v#L248) · definition

```text
∏ {m : N},
unequal m 0
→ ∏ P : Residue m → Type,
  (∏ i : Fin m, P (residue_natural m (fin_value i))) → ∏ z : Residue m, P z
```

### residue_section

[Line 252](../../../Mathematics/Arithmetic/Residues.v#L252) · definition

```text
∏ {m : N}, unequal m 0 → RightInverse (residue m)
```

### residue_congruence_reduction

[Line 256](../../../Mathematics/Arithmetic/Residues.v#L256) · definition

```text
∏ {m n : N},
natural_divides m n
→ ∏ a b : Integer, modular_congruence n a b → modular_congruence m a b
```

### residue_reduction

[Line 260](../../../Mathematics/Arithmetic/Residues.v#L260) · definition

```text
∏ {m n : N}, natural_divides m n → Residue n → Residue m
```

### residue_reduction_hom

[Line 265](../../../Mathematics/Arithmetic/Residues.v#L265) · definition

```text
∏ {m n : N}, natural_divides m n → RingHom (residue_ring n) (residue_ring m)
```

### residue_remainder

[Line 284](../../../Mathematics/Arithmetic/Residues.v#L284) · definition

```text
∏ m n q r : N, n = r + m * q → residue_natural m n = residue_natural m r
```

### residue_square

[Line 290](../../../Mathematics/Arithmetic/Residues.v#L290) · definition

```text
∏ m : N, Residue m → Residue m
```

### residue_cube

[Line 291](../../../Mathematics/Arithmetic/Residues.v#L291) · definition

```text
∏ m : N, Residue m → Residue m
```

### square_remainder

[Line 293](../../../Mathematics/Arithmetic/Residues.v#L293) · definition

```text
∏ m i q r : N,
i * i = r + m * q → residue_square m (residue_natural m i) = residue_natural m r
```

### cube_remainder

[Line 296](../../../Mathematics/Arithmetic/Residues.v#L296) · definition

```text
∏ m i q r : N,
i * i * i = r + m * q → residue_cube m (residue_natural m i) = residue_natural m r
```

### bounded_residue_injective

[Line 301](../../../Mathematics/Arithmetic/Residues.v#L301) · definition

```text
∏ {m : N},
unequal m 0
→ ∏ {r s : N},
  (m > r)%nat_compare
  → (m > s)%nat_compare → residue_natural m r = residue_natural m s → r = s
```

### integer_square_reduction

[Line 307](../../../Mathematics/Arithmetic/Residues.v#L307) · definition

```text
∏ m : N,
(∏ x : Residue m, residue_square m x = x)
→ ∏ a b : Integer, a = b ⊗ b → residue m a = residue m b
```

### zero_residue_product

[Line 312](../../../Mathematics/Arithmetic/Residues.v#L312) · definition

```text
∏ (m : N) (a b : Integer),
residue m a = residue_natural m 0 → residue m (a ⊗ b) = residue_natural m 0
```

### sum_remainder

[Line 317](../../../Mathematics/Arithmetic/Residues.v#L317) · definition

```text
∏ m a b q r : N,
a + b = r + m * q
→ residue_add m (residue_natural m a) (residue_natural m b) = residue_natural m r
```

## Notation in context

[Line 2](../../../Mathematics/Arithmetic/Residues.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/Arithmetic/Residues.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 90](../../../Mathematics/Arithmetic/Residues.v#L90) · `Local Notation Q := (Residue m).`

[Line 91](../../../Mathematics/Arithmetic/Residues.v#L91) · `Local Notation q := (residue m).`
