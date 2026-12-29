# FormalDifferences

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.FormalDifferences.
```

## Definitions and results

### Difference

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L10) · definition

```text
Type
```

### balanced

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L11) · definition

```text
Difference → Difference → Type
```

### balance_relation

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L12) · definition

```text
Difference → Difference → HProp
```

### balance_transitive

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L15) · definition

```text
∏ a b c : Difference, balanced a b → balanced b c → balanced a c
```

### balance_equivalence

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L24) · definition

```text
EquivalenceRelation.relation_pred balanced
```

### Integer

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L27) · definition

```text
Set
```

### difference

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L28) · definition

```text
N → N → Integer
```

### of_nat

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L29) · definition

```text
N → Integer
```

### integer_set

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L30) · definition

```text
is_set Integer
```

### difference_effective

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L32) · definition

```text
∏ a b : Difference, quot a = quot b ↔ balanced a b
```

### of_nat_injective

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L36) · definition

```text
∏ a b : N, of_nat a = of_nat b → a = b
```

### sum_pair

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L39) · definition

```text
Difference → Difference → Difference
```

### neg_pair

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L40) · definition

```text
Difference → Difference
```

### product_pair

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L41) · definition

```text
Difference → Difference → Difference
```

### sum_respects

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L44) · definition

```text
∏ a b : Difference,
balanced a b → ∏ c : Difference, balanced (sum_pair a c) (sum_pair b c)
```

### product_respects

[Line 51](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L51) · definition

```text
∏ a b : Difference,
balanced a b → ∏ c : Difference, balanced (product_pair a c) (product_pair b c)
```

### sum_commutes

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L61) · definition

```text
∏ a b : Difference, balanced (sum_pair a b) (sum_pair b a)
```

### product_commutes

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L63) · definition

```text
∏ a b : Difference, balanced (product_pair a b) (product_pair b a)
```

### integer_add

[Line 66](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L66) · definition

```text
Integer → Integer → Integer
```

### integer_mul

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L70) · definition

```text
Integer → Integer → Integer
```

### integer_neg

[Line 74](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L74) · definition

```text
Integer → Integer
```

### integer_law1

[Line 85](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L85) · definition

```text
∏ f g : Integer → Integer,
(∏ a : Difference, f (quot a) = g (quot a)) → ∏ x : Integer, f x = g x
```

### integer_law2

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L88) · definition

```text
∏ f g : Integer → Integer → Integer,
(∏ a b : Difference, f (quot a) (quot b) = g (quot a) (quot b))
→ ∏ x y : Integer, f x y = g x y
```

### integer_law3

[Line 91](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L91) · definition

```text
∏ f g : Integer → Integer → Integer → Integer,
(∏ a b c : Difference, f (quot a) (quot b) (quot c) = g (quot a) (quot b) (quot c))
→ ∏ x y z : Integer, f x y z = g x y z
```

### integer_add_comm

[Line 103](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L103) · definition

```text
∏ x y : Integer, x ⊕ y = y ⊕ x
```

### integer_add_assoc

[Line 105](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L105) · definition

```text
∏ x y z : Integer, x ⊕ y ⊕ z = x ⊕ (y ⊕ z)
```

### integer_add_zero

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L107) · definition

```text
∏ x : Integer, x ⊕ of_nat 0 = x
```

### integer_add_neg

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L109) · definition

```text
∏ x : Integer, x ⊕ integer_neg x = of_nat 0
```

### integer_mul_comm

[Line 111](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L111) · definition

```text
∏ x y : Integer, x ⊗ y = y ⊗ x
```

### integer_mul_assoc

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L113) · definition

```text
∏ x y z : Integer, x ⊗ y ⊗ z = x ⊗ (y ⊗ z)
```

### integer_mul_one

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L115) · definition

```text
∏ x : Integer, x ⊗ of_nat 1 = x
```

### integer_distrib

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L117) · definition

```text
∏ x y z : Integer, x ⊗ (y ⊕ z) = x ⊗ y ⊕ x ⊗ z
```

### integer_mul_zero

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L119) · definition

```text
∏ x : Integer, x ⊗ of_nat 0 = of_nat 0
```

### neg_mul

[Line 121](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L121) · definition

```text
∏ x y : Integer, integer_neg x ⊗ y = integer_neg (x ⊗ y)
```

### neg_neg

[Line 123](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L123) · definition

```text
∏ x : Integer, integer_neg (integer_neg x) = x
```

### of_nat_add

[Line 126](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L126) · definition

```text
∏ a b : N, of_nat (a + b) = of_nat a ⊕ of_nat b
```

### of_nat_mul

[Line 127](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L127) · definition

```text
∏ a b : N, of_nat (a * b) = of_nat a ⊗ of_nat b
```

### integer_ring

[Line 131](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L131) · definition

```text
CommutativeRing
```

### signed_value

[Line 157](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L157) · definition

```text
SignedMagnitude → Integer
```

### magnitude

[Line 159](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L159) · definition

```text
SignedMagnitude → N
```

### signed_injective

[Line 162](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L162) · definition

```text
∏ s t : SignedMagnitude, signed_value s = signed_value t → s = t
```

### integer_normal_form

[Line 173](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L173) · definition

```text
∏ z : Integer, ∑ s : SignedMagnitude, signed_value s = z
```

### absolute

[Line 187](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L187) · definition

```text
Integer → N
```

### abs_signed

[Line 188](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L188) · definition

```text
∏ s : SignedMagnitude, absolute (signed_value s) = magnitude s
```

### abs_nat

[Line 190](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L190) · definition

```text
∏ n : N, absolute (of_nat n) = n
```

### abs_neg_nat

[Line 191](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L191) · definition

```text
∏ n : N, absolute (integer_neg (of_nat n)) = n
```

### integer_sign_cases

[Line 198](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L198) · definition

```text
∏ P : Integer → Type,
(∏ n : N, P (of_nat n))
→ (∏ n : N, P (integer_neg (of_nat n))) → ∏ z : Integer, P z
```

### abs_neg

[Line 204](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L204) · definition

```text
∏ z : Integer, absolute (integer_neg z) = absolute z
```

### mul_neg

[Line 211](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L211) · definition

```text
∏ x y : Integer, x ⊗ integer_neg y = integer_neg (x ⊗ y)
```

### abs_nat_product

[Line 214](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L214) · definition

```text
∏ (a : N) (y : Integer), absolute (of_nat a ⊗ y) = a * absolute y
```

### abs_mul

[Line 222](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L222) · definition

```text
∏ x y : Integer, absolute (x ⊗ y) = absolute x * absolute y
```

### abs_zero

[Line 230](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L230) · definition

```text
∏ z : Integer, absolute z = 0 → z = of_nat 0
```

### integer_nontrivial

[Line 236](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L236) · definition

```text
of_nat 1 = of_nat 0 → 0
```

### integer_zero_product

[Line 238](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L238) · definition

```text
∏ x y : Integer, x ⊗ y = of_nat 0 → ((x = of_nat 0) + (y = of_nat 0))%type
```

### difference_zero

[Line 246](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L246) · definition

```text
∏ x y : Integer, x ⊕ integer_neg y = of_nat 0 → x = y
```

### integer_cancel

[Line 253](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L253) · definition

```text
∏ a : Integer, (a = of_nat 0 → 0) → ∏ x y : Integer, a ⊗ x = a ⊗ y → x = y
```

### integer_domain

[Line 262](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L262) · definition

```text
IntegralDomainStructure integer_ring
```

### integer_unit_abs

[Line 267](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L267) · definition

```text
∏ x : Integer, unit integer_ring x → absolute x = 1
```

### integer_unit_sign

[Line 270](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L270) · definition

```text
∏ x : Integer,
absolute x = 1 → ((x = of_nat 1) + (x = integer_neg (of_nat 1)))%type
```

### neg_one_unit

[Line 276](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L276) · definition

```text
unit integer_ring (integer_neg (of_nat 1))
```

### units_of_integers

[Line 279](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L279) · definition

```text
∏ x : Integer,
unit integer_ring x ↔ ((x = of_nat 1) + (x = integer_neg (of_nat 1)))%type
```

### unit_of_abs_one

[Line 288](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L288) · definition

```text
∏ x : Integer, absolute x = 1 → unit integer_ring x
```

### integer_le

[Line 294](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L294) · definition

```text
Integer → Integer → Type
```

### integer_lt

[Line 295](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L295) · definition

```text
Integer → Integer → Type
```

### cancel_integer_add

[Line 297](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L297) · definition

```text
∏ x y z : Integer, x ⊕ y = x ⊕ z → y = z
```

### integer_le_refl

[Line 306](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L306) · definition

```text
∏ x : Integer, integer_le x x
```

### integer_le_trans

[Line 307](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L307) · definition

```text
∏ x y z : Integer, integer_le x y → integer_le y z → integer_le x z
```

### integer_le_antisym

[Line 310](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L310) · definition

```text
∏ x y : Integer, integer_le x y → integer_le y x → x = y
```

### of_nat_order

[Line 320](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L320) · definition

```text
∏ m n : N, m ≤ n ↔ integer_le (of_nat m) (of_nat n)
```

### integer_add_swap

[Line 327](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L327) · definition

```text
∏ x y z : Integer, x ⊕ (y ⊕ z) = y ⊕ (x ⊕ z)
```

### integer_mul_swap

[Line 329](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L329) · definition

```text
∏ x y z : Integer, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z)
```

### integer_distrib_right

[Line 331](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L331) · definition

```text
∏ x y z : Integer, (x ⊕ y) ⊗ z = x ⊗ z ⊕ y ⊗ z
```

### zero_add

[Line 334](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L334) · definition

```text
∏ x : Integer, of_nat 0 ⊕ x = x
```

### zero_mul

[Line 335](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L335) · definition

```text
∏ x : Integer, of_nat 0 ⊗ x = of_nat 0
```

### one_mul

[Line 336](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L336) · definition

```text
∏ x : Integer, of_nat 1 ⊗ x = x
```

### cancel_natural_mul

[Line 338](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L338) · definition

```text
∏ a : N, (a = 0 → 0) → ∏ b c : N, a * b = a * c → b = c
```

## Inductives and rules

### SignedMagnitude

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · inductive

```text
Set
```

### nonnegative

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · constructor

```text
N → SignedMagnitude
```

### negative

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · constructor

```text
N → SignedMagnitude
```

### SignedMagnitude_rect

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · definition

```text
∏ P : SignedMagnitude → Type,
(∏ n : N, P (nonnegative n))
→ (∏ n : N, P (negative n)) → ∏ s : SignedMagnitude, P s
```

### SignedMagnitude_ind

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · definition

```text
∏ P : SignedMagnitude → Prop,
(∏ n : N, P (nonnegative n))
→ (∏ n : N, P (negative n)) → ∏ s : SignedMagnitude, P s
```

### SignedMagnitude_rec

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · definition

```text
∏ P : SignedMagnitude → Set,
(∏ n : N, P (nonnegative n))
→ (∏ n : N, P (negative n)) → ∏ s : SignedMagnitude, P s
```

### SignedMagnitude_sind

[Line 153](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L153) · definition

```text
∏ P : SignedMagnitude → SProp,
(∏ n : N, P (nonnegative n))
→ (∏ n : N, P (negative n)) → ∏ s : SignedMagnitude, P s
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 81](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L81) · `Infix "⊕" := integer_add (at level 50, left associativity) : formal_difference_scope.`

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v#L82) · `Infix "⊗" := integer_mul (at level 40, left associativity) : formal_difference_scope.`
