# Integers

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Integers.
```

## Definitions and results

### Integer.of_nat

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L22) · definition

```text
ℕ → ℤ
```

### Integer.magnitude

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L30) · definition

```text
ℤ → ℕ
```

### Integer.neg

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L38) · definition

```text
ℤ → ℤ
```

### Integer.difference

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L48) · definition

```text
ℕ → ℕ → ℤ
```

### Integer.add

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L57) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.sub

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L70) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.mul

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L72) · definition

```text
ℤ → ℤ → ℤ
```

### Integer.one

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L87) · definition

```text
ℤ
```

### Integer.pow

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L88) · definition

```text
ℤ → ℕ → ℤ
```

### Integer.Numerals.read

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L96) · definition

```text
RocqNumberBridge.num_int → ℤ
```

### Integer.Numerals.write

[Line 104](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L104) · definition

```text
ℤ → RocqNumberBridge.num_int
```

### Integer.magnitude_of_nat

[Line 121](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L121) · definition

```text
∏ n : ℕ, Integer.magnitude n = n
```

### Integer.of_nat_injective

[Line 124](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L124) · definition

```text
∏ m n : ℕ, m = n → m = n
```

### Integer.of_nat_add

[Line 127](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L127) · definition

```text
∏ m n : ℕ, (m + n)%nat = (m + n)%Z
```

### Integer.of_nat_mul

[Line 139](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L139) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_mul m n = (m * n)%Z
```

### Integer.add_zero

[Line 152](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L152) · definition

```text
∏ x : ℤ, (x + 0)%Z = x
```

### Integer.mul_zero

[Line 155](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L155) · definition

```text
∏ x : ℤ, (x * 0)%Z = 0%Z
```

### Integer.difference_self

[Line 158](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L158) · definition

```text
∏ n : ℕ, Integer.difference n n = 0%Z
```

### Integer.sub_self

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L161) · definition

```text
∏ x : ℤ, (x - x)%Z = 0%Z
```

## Inductives and rules

### Integer.Nonzero

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · inductive

```text
Type
```

### Integer.positive

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · constructor

```text
ℕ → Integer.Nonzero
```

### Integer.negative

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · constructor

```text
ℕ → Integer.Nonzero
```

### Integer.Nonzero_rect

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Type,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_ind

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Prop,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_rec

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → Set,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Nonzero_sind

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L11) · definition

```text
∏ P : Integer.Nonzero → SProp,
(∏ n : ℕ, P (Integer.positive n))
→ (∏ n : ℕ, P (Integer.negative n)) → ∏ n : Integer.Nonzero, P n
```

### Integer.Integer

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · inductive

```text
Type
```

### Integer.zero

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · constructor

```text
ℤ
```

### Integer.signed

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · constructor

```text
Integer.Nonzero → ℤ
```

### Integer.Integer_rect

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Type,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_ind

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Prop,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_rec

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → Set, P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

### Integer.Integer_sind

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L15) · definition

```text
∏ P : ℤ → SProp,
P 0%Z → (∏ n : Integer.Nonzero, P (Integer.signed n)) → ∏ i : ℤ, P i
```

## Notation in context

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L19) · `Notation "'ℤ'" := Integer : type_scope.`

[Line 114](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L114) · `Infix "+" := add : integer_scope.`

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L115) · `Infix "-" := sub : integer_scope.`

[Line 116](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L116) · `Notation "- x" := (neg x) : integer_scope.`

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L117) · `Infix "*" := mul : integer_scope.`

[Line 118](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v#L118) · `Notation "x ^ n" := (pow x n%_nat) : integer_scope.`
