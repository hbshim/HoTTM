# NaturalArithmetic

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.NaturalArithmetic.
```

## Definitions and results

### add_zero

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L9) · definition

```text
∏ a : N, a + 0 = a
```

### add_succ

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L16) · definition

```text
∏ a b : N, a + Nat.succ b = Nat.succ (a + b)
```

### add_comm

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L26) · definition

```text
∏ a b : N, a + b = b + a
```

### add_assoc

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L35) · definition

```text
∏ a b c : N, a + b + c = a + (b + c)
```

### add_swap

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L45) · definition

```text
∏ a b c : N, a + (b + c) = b + (a + c)
```

### nat_mul

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L73) · definition

```text
N → N → N
```

### mul_zero

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L80) · definition

```text
∏ a : N, a * 0 = 0
```

### mul_succ

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L87) · definition

```text
∏ a b : N, a * Nat.succ b = a + a * b
```

### mul_comm

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L99) · definition

```text
∏ a b : N, a * b = b * a
```

### Unnamed_thm

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L109) · definition

```text
∏ a : N, 1 * a = a
```

### mul_one

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L113) · definition

```text
∏ a : N, a * 1 = a
```

### mul_add

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L119) · definition

```text
∏ a b c : N, (a + b) * c = a * c + b * c
```

### add_mul

[Line 126](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L126) · definition

```text
∏ a b c : N, a * (b + c) = a * b + a * c
```

### mul_assoc

[Line 132](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L132) · definition

```text
∏ a b c : N, a * b * c = a * (b * c)
```

### nat_pred

[Line 139](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L139) · definition

```text
N → N
```

### succ_ne_zero

[Line 140](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L140) · definition

```text
∏ {n : N}, Nat.succ n = 0 → 0
```

### cancel_add

[Line 143](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L143) · definition

```text
∏ a b c : N, a + b = a + c → b = c
```

### nat_code

[Line 149](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L149) · definition

```text
N → N → HProp
```

### nat_code_refl

[Line 154](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L154) · definition

```text
∏ n : N, nat_code n n
```

### nat_decode

[Line 157](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L157) · definition

```text
∏ n m : N, nat_code n m → n = m
```

### nat_decode_refl

[Line 164](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L164) · definition

```text
∏ n : N, nat_decode n n (nat_code_refl n) = refl n
```

### nat_decode_encode

[Line 168](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L168) · definition

```text
∏ {n m : N} (p : n = m),
nat_decode n m (transport (HProp.carrier ∘ nat_code n) p (nat_code_refl n)) = p
```

### nat_is_set

[Line 172](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L172) · definition

```text
is_set N
```

### mul_swap

[Line 179](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L179) · definition

```text
∏ a b c : N, a * (b * c) = b * (a * c)
```

### Unnamed_thm0

[Line 248](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L248) · definition

```text
∏ a b c d : N, a + b + c + d = a + (b + c) + d
```

### Unnamed_thm1

[Line 250](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L250) · definition

```text
∏ a b c : N, (a + b) * c = c * a + c * b
```

### compare_gap

[Line 256](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L256) · definition

```text
∏ a b : N, ((a ≤ b) + (a > b)%nat_compare)%type
```

### le_cases

[Line 267](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L267) · definition

```text
∏ {a b : N}, a ≤ b → ((a = b) + (b > a)%nat_compare)%type
```

### nat_eq_dec

[Line 274](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L274) · definition

```text
∏ a b : N, ((a = b) + (a = b → 0))%type
```

### nat_strong_induction

[Line 287](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L287) · definition

```text
∏ P : N → Type,
(∏ n : N, (∏ k : N, (n > k)%nat_compare → P k) → P n) → ∏ n : N, P n
```

### natural_division

[Line 299](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L299) · definition

```text
∏ a d : N, ∑ q r : N, (a = Nat.succ d * q + r) × (Nat.succ d > r)%nat_compare
```

### natural_zero_product

[Line 316](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L316) · definition

```text
∏ a b : N, a * b = 0 → ((a = 0) + (b = 0))%type
```

### one_product

[Line 325](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L325) · definition

```text
∏ a b : N, a * b = 1 → a = 1
```

### below

[Line 338](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L338) · definition

```text
(N → Type) → N → Type
```

### bounded_search

[Line 340](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L340) · definition

```text
∏ P : N → Type,
(∏ n : N, (P n + (P n → 0))%type) → ∏ n : N, (below P n + (below P n → 0))%type
```

### fin_cases

[Line 359](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L359) · definition

```text
∏ {n : N} (P : Fin (Nat.succ n) → Type),
P Nat.first → (∏ i : Fin n, P (Nat.next i)) → ∏ i : Fin (Nat.succ n), P i
```

### natural_divides

[Line 365](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L365) · definition

```text
N → N → Type
```

### natural_prime

[Line 366](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L366) · definition

```text
N → Type
```

### greater_than_one

[Line 369](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L369) · definition

```text
∏ n : N, (n = 0 → 0) → (n = 1 → 0) → (n > 1)%nat_compare
```

### greater_one_nonzero

[Line 375](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L375) · definition

```text
∏ {n : N}, (n > 1)%nat_compare → n = 0 → 0
```

### greater_one_nonunit

[Line 377](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L377) · definition

```text
∏ {n : N}, (n > 1)%nat_compare → n = 1 → 0
```

### natural_le_antisym

[Line 380](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L380) · definition

```text
∏ a b : N, a ≤ b → b ≤ a → a = b
```

### lt_irreflexive

[Line 387](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L387) · definition

```text
∏ n : N, (n > n)%nat_compare → 0
```

## Notation in context

[Line 3](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L3) · `Local Notation N := Nat.`

[Line 78](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/NaturalArithmetic.v#L78) · `Local Infix "*" := nat_mul : nat_scope.`
