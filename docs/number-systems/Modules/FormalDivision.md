# FormalDivision

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/FormalDivision.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.FormalDivision.
```

## Definitions and results

### negative_division

[Line 13](../../../Mathematics/Arithmetic/FormalDivision.v#L13) · definition

```text
∏ n d : N,
∑ (q : Integer) (r : N),
(integer_neg (of_nat (Nat.succ n)) = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r)
× (Nat.succ d > r)%nat_compare
```

### division_by_positive

[Line 31](../../../Mathematics/Arithmetic/FormalDivision.v#L31) · definition

```text
∏ (a : Integer) (d : N),
∑ (q : Integer) (r : N),
(a = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × (Nat.succ d > r)%nat_compare
```

### integer_division

[Line 47](../../../Mathematics/Arithmetic/FormalDivision.v#L47) · definition

```text
∏ a b : Integer,
(b = of_nat 0 → 0)
→ ∑ (q : Integer) (r : N), (a = b ⊗ q ⊕ of_nat r) × (absolute b > r)%nat_compare
```

## Notation in context

[Line 2](../../../Mathematics/Arithmetic/FormalDivision.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/Arithmetic/FormalDivision.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
