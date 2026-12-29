# BinaryNaturals

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.BinaryNaturals.
```

## Definitions and results

### BinaryNaturals.positive_value

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L11) · definition

```text
BinPositive → N
```

### BinaryNaturals.value

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L18) · definition

```text
BinNat → N
```

### BinaryNaturals.of_natural

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L21) · definition

```text
N → BinNat
```

### BinaryNaturals.double

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L24) · definition

```text
BinNat → BinNat
```

### BinaryNaturals.of_natural_double

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L27) · definition

```text
∏ n : N,
BinaryNaturals.of_natural (n + n) =
BinaryNaturals.double (BinaryNaturals.of_natural n)
```

### BinaryNaturals.positive_successor_value

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L37) · definition

```text
∏ p : BinPositive,
BinaryNaturals.positive_value (RocqNumberBridge.BinaryDigits.positive_succ p) =
Nat.succ (BinaryNaturals.positive_value p)
```

### BinaryNaturals.value_of_natural

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L46) · definition

```text
∏ n : N, BinaryNaturals.value (BinaryNaturals.of_natural n) = n
```

### BinaryNaturals.of_natural_value

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L55) · definition

```text
∏ x : BinNat, BinaryNaturals.of_natural (BinaryNaturals.value x) = x
```

### BinaryNaturals.encoding

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L65) · definition

```text
N ≃ BinNat
```

### BinaryNaturals.carrier_identity

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L67) · definition

```text
N = BinNat
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/BinaryNaturals.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
