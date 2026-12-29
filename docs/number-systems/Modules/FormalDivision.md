# FormalDivision

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.FormalDivision.
```

## Definitions and results

### negative_division

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v#L13) · definition

```text
∏ n d : N,
∑ (q : Integer) (r : N),
(integer_neg (of_nat (Nat.succ n)) = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r)
× (Nat.succ d > r)%nat_compare
```

### division_by_positive

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v#L31) · definition

```text
∏ (a : Integer) (d : N),
∑ (q : Integer) (r : N),
(a = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × (Nat.succ d > r)%nat_compare
```

### integer_division

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v#L47) · definition

```text
∏ a b : Integer,
(b = of_nat 0 → 0)
→ ∑ (q : Integer) (r : N), (a = b ⊗ q ⊕ of_nat r) × (absolute b > r)%nat_compare
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDivision.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
