# Integers

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Integers.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Integers.
```

## Definitions and results

### Integer.of_nat

[Line 22](../../../Mathematics/Arithmetic/Integers.v#L22) · definition

```text
ℕ → ℤ
```

### Integer.magnitude

[Line 30](../../../Mathematics/Arithmetic/Integers.v#L30) · definition

```text
ℤ → ℕ
```

### Integer.neg

[Line 38](../../../Mathematics/Arithmetic/Integers.v#L38) · definition

```text
ℤ → ℤ
```

### Integer.difference

[Line 47](../../../Mathematics/Arithmetic/Integers.v#L47) · definition

```text
ℕ → ℕ → ℤ
```

### Integer.add

[Line 56](../../../Mathematics/Arithmetic/Integers.v#L56) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.sub

[Line 69](../../../Mathematics/Arithmetic/Integers.v#L69) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.mul

[Line 71](../../../Mathematics/Arithmetic/Integers.v#L71) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.one

[Line 86](../../../Mathematics/Arithmetic/Integers.v#L86) · definition

```text
ℤ
```

### Integer.pow

[Line 87](../../../Mathematics/Arithmetic/Integers.v#L87) · definition

```text
ℤ → ℕ → ℤ
```

### Integer.Numerals.read

[Line 95](../../../Mathematics/Arithmetic/Integers.v#L95) · definition

```text
RocqNumberBridge.num_int → ℤ
```

### Integer.Numerals.write

[Line 103](../../../Mathematics/Arithmetic/Integers.v#L103) · definition

```text
ℤ → RocqNumberBridge.num_int
```

### Integer.magnitude_of_nat

[Line 120](../../../Mathematics/Arithmetic/Integers.v#L120) · definition

```text
∏ n : ℕ, Integer.magnitude n = n
```

### Integer.of_nat_injective

[Line 123](../../../Mathematics/Arithmetic/Integers.v#L123) · definition

```text
∏ m n : ℕ, m = n → m = n
```

### Integer.of_nat_add

[Line 126](../../../Mathematics/Arithmetic/Integers.v#L126) · definition

```text
∏ m n : ℕ, (m + n)%nat = (m + n)%Z
```

### Integer.of_nat_mul

[Line 138](../../../Mathematics/Arithmetic/Integers.v#L138) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_mul m n = (m * n)%Z
```

### Integer.add_zero

[Line 151](../../../Mathematics/Arithmetic/Integers.v#L151) · definition

```text
∏ x : ℤ, (x + 0)%Z = x
```

### Integer.mul_zero

[Line 154](../../../Mathematics/Arithmetic/Integers.v#L154) · definition

```text
∏ x : ℤ, (x * 0)%Z = 0%Z
```

### Integer.difference_self

[Line 157](../../../Mathematics/Arithmetic/Integers.v#L157) · definition

```text
∏ n : ℕ, Integer.difference n n = 0%Z
```

### Integer.sub_self

[Line 160](../../../Mathematics/Arithmetic/Integers.v#L160) · definition

```text
∏ x : ℤ, (x - x)%Z = 0%Z
```

## Inductives and rules

### Integer.Nonzero

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · inductive

```text
Type
```

### Integer.positive

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · constructor

```text
ℕ → Integer.Nonzero
```

### Integer.negative

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · constructor

```text
ℕ → Integer.Nonzero
```

### Integer.Nonzero_rect

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Type,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_ind

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Prop,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_rec

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Set,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_sind

[Line 11](../../../Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → SProp,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Integer

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · inductive

```text
Type
```

### Integer.zero

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · constructor

```text
ℤ
```

### Integer.signed

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · constructor

```text
Integer.Nonzero → ℤ
```

### Integer.Integer_rect

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Type,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_ind

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Prop,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_rec

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Set, P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_sind

[Line 15](../../../Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → SProp,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

## Notation in context

[Line 19](../../../Mathematics/Arithmetic/Integers.v#L19) · `Notation "'ℤ'" := Integer : type_scope.`

[Line 113](../../../Mathematics/Arithmetic/Integers.v#L113) · `Infix "+" := add : integer_scope.`

[Line 114](../../../Mathematics/Arithmetic/Integers.v#L114) · `Infix "-" := sub : integer_scope.`

[Line 115](../../../Mathematics/Arithmetic/Integers.v#L115) · `Notation "- x" := (neg x) : integer_scope.`

[Line 116](../../../Mathematics/Arithmetic/Integers.v#L116) · `Infix "*" := mul : integer_scope.`

[Line 117](../../../Mathematics/Arithmetic/Integers.v#L117) · `Notation "x ^ n" := (pow x n%_nat) : integer_scope.`
