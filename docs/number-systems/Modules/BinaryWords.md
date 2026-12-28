# BinaryWords

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/BinaryWords.v)

```text
Require Import HoTTM.Mathematics.BinaryWords.
```

## Definitions and results

### binary_capacity

[Line 8](../../../Mathematics/BinaryWords.v#L8) · definition

```text
N → N
```

### two_blocks

[Line 11](../../../Mathematics/BinaryWords.v#L11) · definition

```text
∏ A : Type, 2 × A ≃ A + A
```

### binary_word_indices

[Line 20](../../../Mathematics/BinaryWords.v#L20) · definition

```text
∏ n : N, finite_tuple 2 n ≃ Fin (binary_capacity n)
```

### rotate_tuple

[Line 37](../../../Mathematics/BinaryWords.v#L37) · definition

```text
∏ (A : Type) (n : N), finite_tuple A (Nat.succ n) ≃ finite_tuple A (Nat.succ n)
```

### reverse_tuple

[Line 49](../../../Mathematics/BinaryWords.v#L49) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n ≃ finite_tuple A n
```

### little_endian_word_indices

[Line 58](../../../Mathematics/BinaryWords.v#L58) · definition

```text
∏ n : N, finite_tuple 2 n ≃ Fin (binary_capacity n)
```

### bounded_word_equiv

[Line 61](../../../Mathematics/BinaryWords.v#L61) · definition

```text
∏ n : N, finite_tuple 2 n ≃ (∑ k : N, (binary_capacity n > k)%nat_compare)
```

## Notation in context

[Line 2](../../../Mathematics/BinaryWords.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/BinaryWords.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
