# IntegerComparison

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.IntegerComparison.
```

## Definitions and results

### Comparison.encode

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L13) · definition

```text
ℤ → SignedMagnitude
```

### Comparison.decode

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L21) · definition

```text
SignedMagnitude → ℤ
```

### Comparison.decode_encode

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L25) · definition

```text
∏ x : ℤ, Comparison.decode (Comparison.encode x) = x
```

### Comparison.encode_decode

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L28) · definition

```text
∏ s : SignedMagnitude, Comparison.encode (Comparison.decode s) = s
```

### Comparison.value

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L32) · definition

```text
ℤ → Integer
```

### Comparison.normalize

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L33) · definition

```text
Integer → ℤ
```

### Comparison.injective

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L35) · definition

```text
∏ {x y : ℤ}, Comparison.value x = Comparison.value y → x = y
```

### Comparison.value_normalize

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L38) · definition

```text
∏ z : Integer, Comparison.value (Comparison.normalize z) = z
```

### Comparison.equivalence

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L43) · definition

```text
ℤ ≃ Integer
```

### Comparison.carrier_set

[Line 51](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L51) · definition

```text
is_set ℤ
```

### Comparison.value_of_nat

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L54) · definition

```text
∏ n : ℕ, Comparison.value n = of_nat n
```

### Comparison.value_neg

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L57) · definition

```text
∏ x : ℤ, Comparison.value (- x) = integer_neg (Comparison.value x)
```

### Comparison.absolute_value

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L60) · definition

```text
∏ x : ℤ, absolute (Comparison.value x) = Integer.magnitude x
```

### Comparison.value_difference

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L63) · definition

```text
∏ m n : ℕ, Comparison.value (Integer.difference m n) = difference m n
```

### Comparison.opposite_signs

[Line 74](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L74) · definition

```text
∏ m n : ℕ,
Comparison.value (Integer.difference m n) =
of_nat (Nat.succ m) ⊕ integer_neg (of_nat (Nat.succ n))
```

### Comparison.value_add

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L80) · definition

```text
∏ x y : ℤ, Comparison.value (x + y) = Comparison.value x ⊕ Comparison.value y
```

### Comparison.tail_add

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L96) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_add m n = (m + n)%nat
```

### Comparison.accumulate

[Line 103](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L103) · definition

```text
∏ m n r : ℕ, RocqNumberBridge.tail_addmul r m n = (nat_mul m n + r)%nat
```

### Comparison.tail_mul

[Line 114](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L114) · definition

```text
∏ m n : ℕ, RocqNumberBridge.tail_mul m n = nat_mul m n
```

### Comparison.positive_product

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L117) · definition

```text
∏ m n : ℕ, Comparison.value (RocqNumberBridge.tail_mul m n) = of_nat m ⊗ of_nat n
```

### Comparison.value_mul

[Line 122](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L122) · definition

```text
∏ x y : ℤ, Comparison.value (x * y) = Comparison.value x ⊗ Comparison.value y
```

### Comparison.graph

[Line 143](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L143) · definition

```text
(ℤ <=> Integer)%P
```

### Comparison.reverse

[Line 144](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L144) · definition

```text
(Integer <=> ℤ)%P
```

### Comparison.empty_graph

[Line 145](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L145) · definition

```text
Param10.Rel 0 0
```

### Comparison.add_graph

[Line 147](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L147) · definition

```text
∏ (x : ℤ) (u : Integer),
Comparison.graph x u
→ ∏ (y : ℤ) (v : Integer), Comparison.graph y v → Comparison.graph (x + y) (u ⊕ v)
```

### Comparison.mul_graph

[Line 150](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L150) · definition

```text
∏ (x : ℤ) (u : Integer),
Comparison.graph x u
→ ∏ (y : ℤ) (v : Integer), Comparison.graph y v → Comparison.graph (x * y) (u ⊗ v)
```

### Comparison.old_zero

[Line 155](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L155) · definition

```text
Integer
```

### Comparison.zero_graph

[Line 156](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L156) · definition

```text
Comparison.graph 0 Comparison.old_zero
```

### SignedRing.add_comm

[Line 166](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L166) · definition

```text
∏ x y : ℤ, x + y = y + x
```

### SignedRing.add_assoc

[Line 169](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L169) · definition

```text
∏ x y z : ℤ, x + y + z = x + (y + z)
```

### SignedRing.mul_comm

[Line 172](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L172) · definition

```text
∏ x y : ℤ, x * y = y * x
```

### SignedRing.mul_assoc

[Line 175](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L175) · definition

```text
∏ x y z : ℤ, x * y * z = x * (y * z)
```

### SignedRing.distrib

[Line 178](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L178) · definition

```text
∏ x y z : ℤ, x * (y + z) = x * y + x * z
```

### SignedRing.ring

[Line 181](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L181) · definition

```text
CommutativeRing
```

### SignedRing.cancel

[Line 205](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L205) · definition

```text
∏ a : ℤ, (a = 0 → 0) → ∏ x y : ℤ, a * x = a * y → x = y
```

### SignedRing.domain

[Line 209](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L209) · definition

```text
IntegralDomainStructure SignedRing.ring
```

### SignedRing.magnitude_mul

[Line 216](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L216) · definition

```text
∏ a b : ℤ,
Integer.magnitude (a * b) = nat_mul (Integer.magnitude a) (Integer.magnitude b)
```

### SignedRing.nondecrease

[Line 226](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L226) · definition

```text
∏ a b : ℤ, (b = 0 → 0) → Integer.magnitude a ≤ Integer.magnitude (a * b)
```

## Transfer helpers

### SignedRing.graph_weakened_to_33

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param33.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_32a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param32a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_32b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param32b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_31

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param31.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_30

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param30.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a3

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a3.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a2a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a2a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a2b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a2b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a1

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a1.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a0

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a0.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b3

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b3.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b2a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b2a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b2b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b2b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b1

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b1.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b0

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b0.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_13

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param13.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_12a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param12a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_12b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param12b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_11

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param11.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_10

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param10.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_03

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param03.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_02a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param02a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_02b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param02b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_01

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param01.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_00

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param00.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_43

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param43.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_42a

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param42a.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_42b

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param42b.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_41

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param41.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_40

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param40.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_34

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param34.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2a4

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2a4.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_2b4

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param2b4.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_14

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param14.Rel ℤ Integer
```

### SignedRing.graph_weakened_to_04

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param04.Rel ℤ Integer
```

### SignedRing.empty_graph_weakened_to_00

[Line 161](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v#L161) · definition

```text
Param00.Rel 0 0
```
