# IntegerComparison

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/IntegerComparison.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.IntegerComparison.
```

## Definitions and results

### Comparison.encode

[Line 13](../../../Mathematics/Arithmetic/IntegerComparison.v#L13) · definition

```text
ℤ → SignedMagnitude
```

### Comparison.decode

[Line 21](../../../Mathematics/Arithmetic/IntegerComparison.v#L21) · definition

```text
SignedMagnitude → ℤ
```

### Comparison.decode_encode

[Line 25](../../../Mathematics/Arithmetic/IntegerComparison.v#L25) · definition

```text
∏ x : ℤ, Comparison.decode (Comparison.encode x) = x
```

### Comparison.encode_decode

[Line 28](../../../Mathematics/Arithmetic/IntegerComparison.v#L28) · definition

```text
∏ s : SignedMagnitude, Comparison.encode (Comparison.decode s) = s
```

### Comparison.value

[Line 31](../../../Mathematics/Arithmetic/IntegerComparison.v#L31) · definition

```text
ℤ → Integer
```

### Comparison.normalize

[Line 32](../../../Mathematics/Arithmetic/IntegerComparison.v#L32) · definition

```text
Integer → ℤ
```

### Comparison.injective

[Line 34](../../../Mathematics/Arithmetic/IntegerComparison.v#L34) · definition

```text
∏ {x y : ℤ}, Comparison.value x = Comparison.value y → x = y
```

### Comparison.value_normalize

[Line 37](../../../Mathematics/Arithmetic/IntegerComparison.v#L37) · definition

```text
∏ z : Integer, Comparison.value (Comparison.normalize z) = z
```

### Comparison.equivalence

[Line 41](../../../Mathematics/Arithmetic/IntegerComparison.v#L41) · definition

```text
ℤ ≃ Integer
```

### Comparison.carrier_set

[Line 49](../../../Mathematics/Arithmetic/IntegerComparison.v#L49) · definition

```text
is_set ℤ
```

### Comparison.value_of_nat

[Line 52](../../../Mathematics/Arithmetic/IntegerComparison.v#L52) · definition

```text
∏ n : ℕ, Comparison.value n = of_nat n
```

### Comparison.value_neg

[Line 55](../../../Mathematics/Arithmetic/IntegerComparison.v#L55) · definition

```text
∏ x : ℤ, Comparison.value (- x) = integer_neg (Comparison.value x)
```

### Comparison.absolute_value

[Line 58](../../../Mathematics/Arithmetic/IntegerComparison.v#L58) · definition

```text
∏ x : ℤ, absolute (Comparison.value x) = Integer.magnitude x
```

### Comparison.value_difference

[Line 61](../../../Mathematics/Arithmetic/IntegerComparison.v#L61) · definition

```text
∏ m n : ℕ, Comparison.value (Integer.difference m n) = difference m n
```

### Comparison.opposite_signs

[Line 72](../../../Mathematics/Arithmetic/IntegerComparison.v#L72) · definition

```text
∏ m n : ℕ,
Comparison.value (Integer.difference m n) =
of_nat (Nat.succ m) ⊕ integer_neg (of_nat (Nat.succ n))
```

### Comparison.value_add

[Line 78](../../../Mathematics/Arithmetic/IntegerComparison.v#L78) · definition

```text
∏ x y : ℤ, Comparison.value (x + y) = Comparison.value x ⊕ Comparison.value y
```

### Comparison.tail_add

[Line 94](../../../Mathematics/Arithmetic/IntegerComparison.v#L94) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_add m n = (m + n)%nat
```

### Comparison.accumulate

[Line 101](../../../Mathematics/Arithmetic/IntegerComparison.v#L101) · definition

```text
∏ m n r : ℕ, RocqNumberBridge.tail_addmul r m n = (nat_mul m n + r)%nat
```

### Comparison.tail_mul

[Line 112](../../../Mathematics/Arithmetic/IntegerComparison.v#L112) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_mul m n = nat_mul m n
```

### Comparison.positive_product

[Line 115](../../../Mathematics/Arithmetic/IntegerComparison.v#L115) · definition

```text
∏ m n : ℕ, Comparison.value (RocqNumberBridge.tail_mul m n) = of_nat m ⊗ of_nat n
```

### Comparison.value_mul

[Line 119](../../../Mathematics/Arithmetic/IntegerComparison.v#L119) · definition

```text
∏ x y : ℤ, Comparison.value (x * y) = Comparison.value x ⊗ Comparison.value y
```

### Comparison.graph

[Line 140](../../../Mathematics/Arithmetic/IntegerComparison.v#L140) · definition

```text
(ℤ <=> Integer)%P
```

### Comparison.reverse

[Line 141](../../../Mathematics/Arithmetic/IntegerComparison.v#L141) · definition

```text
(Integer <=> ℤ)%P
```

### Comparison.empty_graph

[Line 142](../../../Mathematics/Arithmetic/IntegerComparison.v#L142) · definition

```text
Param10.Rel 0 0
```

### Comparison.add_graph

[Line 144](../../../Mathematics/Arithmetic/IntegerComparison.v#L144) · definition

```text
∏ (x : ℤ) (u : Integer),
Comparison.graph x u
→ ∏ (y : ℤ) (v : Integer), Comparison.graph y v → Comparison.graph (x + y) (u ⊕ v)
```

### Comparison.mul_graph

[Line 147](../../../Mathematics/Arithmetic/IntegerComparison.v#L147) · definition

```text
∏ (x : ℤ) (u : Integer),
Comparison.graph x u
→ ∏ (y : ℤ) (v : Integer), Comparison.graph y v → Comparison.graph (x * y) (u ⊗ v)
```

### Comparison.old_zero

[Line 152](../../../Mathematics/Arithmetic/IntegerComparison.v#L152) · definition

```text
Integer
```

### Comparison.zero_graph

[Line 153](../../../Mathematics/Arithmetic/IntegerComparison.v#L153) · definition

```text
Comparison.graph 0 Comparison.old_zero
```

### SignedRing.add_comm

[Line 163](../../../Mathematics/Arithmetic/IntegerComparison.v#L163) · definition

```text
∏ x y : ℤ, x + y = y + x
```

### SignedRing.add_assoc

[Line 166](../../../Mathematics/Arithmetic/IntegerComparison.v#L166) · definition

```text
∏ x y z : ℤ, x + y + z = x + (y + z)
```

### SignedRing.mul_comm

[Line 169](../../../Mathematics/Arithmetic/IntegerComparison.v#L169) · definition

```text
∏ x y : ℤ, x * y = y * x
```

### SignedRing.mul_assoc

[Line 172](../../../Mathematics/Arithmetic/IntegerComparison.v#L172) · definition

```text
∏ x y z : ℤ, x * y * z = x * (y * z)
```

### SignedRing.distrib

[Line 175](../../../Mathematics/Arithmetic/IntegerComparison.v#L175) · definition

```text
∏ x y z : ℤ, x * (y + z) = x * y + x * z
```

### SignedRing.ring

[Line 178](../../../Mathematics/Arithmetic/IntegerComparison.v#L178) · definition

```text
CommutativeRing
```

### SignedRing.cancel

[Line 202](../../../Mathematics/Arithmetic/IntegerComparison.v#L202) · definition

```text
∏ a : ℤ, (a = 0 → 0) → ∏ x y : ℤ, a * x = a * y → x = y
```

### SignedRing.domain

[Line 206](../../../Mathematics/Arithmetic/IntegerComparison.v#L206) · definition

```text
IntegralDomainStructure SignedRing.ring
```

### SignedRing.magnitude_mul

[Line 213](../../../Mathematics/Arithmetic/IntegerComparison.v#L213) · definition

```text
∏ a b : ℤ,
Integer.magnitude (a * b) = nat_mul (Integer.magnitude a) (Integer.magnitude b)
```

### SignedRing.nondecrease

[Line 223](../../../Mathematics/Arithmetic/IntegerComparison.v#L223) · definition

```text
∏ a b : ℤ, (b = 0 → 0) → Integer.magnitude a ≤ Integer.magnitude (a * b)
```

## Transfer helpers

### SignedRing.graph_weakened_to_33

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param33.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_32a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param32a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_32b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param32b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_31

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param31.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_30

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param30.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a3

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a3.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a2a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a2a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a2b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a2b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a1

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a1.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a0

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a0.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b3

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b3.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b2a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b2a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b2b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b2b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b1

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b1.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b0

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b0.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_13

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param13.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_12a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param12a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_12b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param12b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_11

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param11.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_10

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param10.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_03

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param03.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_02a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param02a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_02b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param02b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_01

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param01.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_00

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param00.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_43

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param43.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_42a

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param42a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_42b

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param42b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_41

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param41.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_40

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param40.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_34

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param34.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a4

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2a4.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b4

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param2b4.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_14

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param14.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_04

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param04.Rel ℤ Integer
```

### SignedRing.empty_graph_weakened_to_00

[Line 158](../../../Mathematics/Arithmetic/IntegerComparison.v#L158) · definition

```text
Param00.Rel 0 0
```
