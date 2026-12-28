# IntegerFactorization

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/IntegerFactorization.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.IntegerFactorization.
```

## Definitions and results

### unit_product

[Line 17](../../../Mathematics/Arithmetic/IntegerFactorization.v#L17) · definition

```text
∏ a b : Integer,
unit integer_ring a → unit integer_ring b → unit integer_ring (a ⊗ b)
```

### factorization_unit

[Line 26](../../../Mathematics/Arithmetic/IntegerFactorization.v#L26) · definition

```text
∏ x : Integer, unit integer_ring x → Factorization integer_ring x
```

### factorization_single

[Line 34](../../../Mathematics/Arithmetic/IntegerFactorization.v#L34) · definition

```text
∏ p : Integer, irreducible integer_ring p → Factorization integer_ring p
```

### factorization_product

[Line 42](../../../Mathematics/Arithmetic/IntegerFactorization.v#L42) · definition

```text
∏ x y : Integer,
Factorization integer_ring x
→ Factorization integer_ring y → Factorization integer_ring (x ⊗ y)
```

### proper_splitting

[Line 60](../../../Mathematics/Arithmetic/IntegerFactorization.v#L60) · definition

```text
N → Type
```

### decide_splitting

[Line 61](../../../Mathematics/Arithmetic/IntegerFactorization.v#L61) · definition

```text
∏ n : N, (proper_splitting n + (proper_splitting n → 0))%type
```

### proper_factor_bound

[Line 64](../../../Mathematics/Arithmetic/IntegerFactorization.v#L64) · definition

```text
∏ a b : N, (a * b = 0 → 0) → (b = 1 → 0) → (a * b > a)%nat_compare
```

### irreducible_without_splitting

[Line 76](../../../Mathematics/Arithmetic/IntegerFactorization.v#L76) · definition

```text
∏ n : N,
(n = 0 → 0)
→ (n = 1 → 0) → (proper_splitting n → 0) → irreducible integer_ring (of_nat n)
```

### factorize_natural

[Line 98](../../../Mathematics/Arithmetic/IntegerFactorization.v#L98) · definition

```text
∏ n : N, (n = 0 → 0) → Factorization integer_ring (of_nat n)
```

### negate_factorization

[Line 116](../../../Mathematics/Arithmetic/IntegerFactorization.v#L116) · definition

```text
∏ x : Integer,
Factorization integer_ring x → Factorization integer_ring (integer_neg x)
```

### integer_factorization

[Line 131](../../../Mathematics/Arithmetic/IntegerFactorization.v#L131) · definition

```text
∏ z : Integer, (z = of_nat 0 → 0) → Factorization integer_ring z
```

### find_associate

[Line 145](../../../Mathematics/Arithmetic/IntegerFactorization.v#L145) · definition

```text
∏ p : Integer,
irreducible integer_ring p
→ ∏ ys : Factors integer_ring,
  all_factors (irreducible integer_ring) ys
  → p ∣ Factorization.product integer_ring ys
    → ∑ (q : integer_ring) (zs : Factors integer_ring),
      Removal q ys zs × associated integer_ring q p
```

### match_products

[Line 161](../../../Mathematics/Arithmetic/IntegerFactorization.v#L161) · definition

```text
∏ xs ys : Factors integer_ring,
all_factors (irreducible integer_ring) xs
→ all_factors (irreducible integer_ring) ys
  → ∏ u v : integer_ring,
    unit integer_ring u
    → unit integer_ring v
      → u ⊗ Factorization.product integer_ring xs =
        v ⊗ Factorization.product integer_ring ys
        → Matching (associated integer_ring) xs ys
```

### integer_factorization_unique

[Line 194](../../../Mathematics/Arithmetic/IntegerFactorization.v#L194) · definition

```text
∏ (x : Integer) (f g : Factorization integer_ring x),
Matching (associated integer_ring) (Factorization.factors f)
  (Factorization.factors g)
```

### integer_factorization_permutation

[Line 200](../../../Mathematics/Arithmetic/IntegerFactorization.v#L200) · definition

```text
∏ (z : Integer) (f g : Factorization integer_ring z),
(factor_count (Factorization.factors f) = factor_count (Factorization.factors g))
× IndexMatching (associated integer_ring) (Factorization.factors f)
    (Factorization.factors g)
```

### abs_product

[Line 205](../../../Mathematics/Arithmetic/IntegerFactorization.v#L205) · definition

```text
∏ xs : Factors Integer,
absolute (Factorization.product integer_ring xs) =
natural_product (map_factors absolute xs)
```

### of_nat_product

[Line 209](../../../Mathematics/Arithmetic/IntegerFactorization.v#L209) · definition

```text
∏ xs : Factors N,
of_nat (natural_product xs) =
Factorization.product integer_ring (map_factors of_nat xs)
```

### NumericalFactorization

[Line 214](../../../Mathematics/Arithmetic/IntegerFactorization.v#L214) · definition

```text
N → Type
```

### normalize_factorization

[Line 217](../../../Mathematics/Arithmetic/IntegerFactorization.v#L217) · definition

```text
∏ n : N, Factorization integer_ring (of_nat n) → NumericalFactorization n
```

### embed_factorization

[Line 226](../../../Mathematics/Arithmetic/IntegerFactorization.v#L226) · definition

```text
∏ n : N, NumericalFactorization n → Factorization integer_ring (of_nat n)
```

### abs_of_nat_list

[Line 234](../../../Mathematics/Arithmetic/IntegerFactorization.v#L234) · definition

```text
∏ xs : Factors N, map_factors absolute (map_factors of_nat xs) = xs
```

### NumericalUniqueness

[Line 241](../../../Mathematics/Arithmetic/IntegerFactorization.v#L241) · definition

```text
N → Type
```

## Notation in context

[Line 2](../../../Mathematics/Arithmetic/IntegerFactorization.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/Arithmetic/IntegerFactorization.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 9](../../../Mathematics/Arithmetic/IntegerFactorization.v#L9) · `Local Notation "a ∣ b" := (divides integer_ring a b) (at level 70) : formal_difference_scope.`
