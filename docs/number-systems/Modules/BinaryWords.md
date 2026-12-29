# BinaryWords

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v)

```text
Require Import HoTTM.Mathematics.BinaryWords.
```

## Definitions and results

### binary_capacity

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L8) · definition

```text
N → N
```

### two_blocks

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L11) · definition

```text
∏ A : Type, 2 × A ≃ A + A
```

### binary_word_indices

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L20) · definition

```text
∏ n : N, finite_tuple 2 n ≃ Fin (binary_capacity n)
```

### rotate_tuple

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L37) · definition

```text
∏ (A : Type) (n : N), finite_tuple A (Nat.succ n) ≃ finite_tuple A (Nat.succ n)
```

### reverse_tuple

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L49) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n ≃ finite_tuple A n
```

### little_endian_word_indices

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L58) · definition

```text
∏ n : N, finite_tuple 2 n ≃ Fin (binary_capacity n)
```

### bounded_word_equiv

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L61) · definition

```text
∏ n : N, finite_tuple 2 n ≃ (∑ k : N, (binary_capacity n > k)%nat_compare)
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/BinaryWords.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
