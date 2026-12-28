# Quaternions

[Why the order of quaternion products matters](../Quaternions.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Algebra/Quaternions.v)

```text
Require Import HoTTM.Mathematics.Algebra.Quaternions.
```

## Definitions and results

### Hamilton.ext

[Line 32](../../../Mathematics/Algebra/Quaternions.v#L32) · definition

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Quaternion.first x = Quaternion.first y
→ Quaternion.second x = Quaternion.second y → x = y
```

### Hamilton.carrier_set

[Line 37](../../../Mathematics/Algebra/Quaternions.v#L37) · definition

```text
∏ R : CommutativeRing, is_set (Quaternion R)
```

### Hamilton.of_complex

[Line 45](../../../Mathematics/Algebra/Quaternions.v#L45) · definition

```text
∏ R : CommutativeRing, ComplexNumbers.ring R → Quaternion R
```

### Hamilton.scalar

[Line 46](../../../Mathematics/Algebra/Quaternions.v#L46) · definition

```text
∏ R : CommutativeRing, R → Quaternion R
```

### Hamilton.zero

[Line 47](../../../Mathematics/Algebra/Quaternions.v#L47) · definition

```text
∏ R : CommutativeRing, Quaternion R
```

### Hamilton.one

[Line 48](../../../Mathematics/Algebra/Quaternions.v#L48) · definition

```text
∏ R : CommutativeRing, Quaternion R
```

### Hamilton.i

[Line 49](../../../Mathematics/Algebra/Quaternions.v#L49) · definition

```text
∏ R : CommutativeRing, Quaternion R
```

### Hamilton.j

[Line 50](../../../Mathematics/Algebra/Quaternions.v#L50) · definition

```text
∏ R : CommutativeRing, Quaternion R
```

### Hamilton.k

[Line 51](../../../Mathematics/Algebra/Quaternions.v#L51) · definition

```text
∏ R : CommutativeRing, Quaternion R
```

### Hamilton.add

[Line 52](../../../Mathematics/Algebra/Quaternions.v#L52) · definition

```text
∏ R : CommutativeRing, Quaternion R → Quaternion R → Quaternion R
```

### Hamilton.neg

[Line 53](../../../Mathematics/Algebra/Quaternions.v#L53) · definition

```text
∏ R : CommutativeRing, Quaternion R → Quaternion R
```

### Hamilton.mul

[Line 54](../../../Mathematics/Algebra/Quaternions.v#L54) · definition

```text
∏ R : CommutativeRing, Quaternion R → Quaternion R → Quaternion R
```

### Hamilton.conjugate

[Line 57](../../../Mathematics/Algebra/Quaternions.v#L57) · definition

```text
∏ R : CommutativeRing, Quaternion R → Quaternion R
```

### Hamilton.norm_squared

[Line 58](../../../Mathematics/Algebra/Quaternions.v#L58) · definition

```text
∏ R : CommutativeRing, Quaternion R → R
```

### Hamilton.injective

[Line 59](../../../Mathematics/Algebra/Quaternions.v#L59) · definition

```text
∏ (R : CommutativeRing) (x y : ComplexNumbers.ring R),
Hamilton.of_complex R x = Hamilton.of_complex R y → x = y
```

### Hamilton.scalar_injective

[Line 60](../../../Mathematics/Algebra/Quaternions.v#L60) · definition

```text
∏ (R : CommutativeRing) (x y : R),
Hamilton.scalar R x = Hamilton.scalar R y → x = y
```

### Hamilton.bar_zero

[Line 63](../../../Mathematics/Algebra/Quaternions.v#L63) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.conjugate R (CommutativeRing.zero (ComplexNumbers.ring R)) =
CommutativeRing.zero (ComplexNumbers.ring R)
```

### Hamilton.bar_one

[Line 64](../../../Mathematics/Algebra/Quaternions.v#L64) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.conjugate R (CommutativeRing.one (ComplexNumbers.ring R)) =
CommutativeRing.one (ComplexNumbers.ring R)
```

### Hamilton.bar_mul

[Line 65](../../../Mathematics/Algebra/Quaternions.v#L65) · definition

```text
∏ (R : CommutativeRing) (x y : ComplexNumbers.ring R),
ComplexNumbers.conjugate R (CommutativeRing.mul (ComplexNumbers.ring R) x y) =
CommutativeRing.mul (ComplexNumbers.ring R) (ComplexNumbers.conjugate R x)
  (ComplexNumbers.conjugate R y)
```

### Hamilton.bar_add

[Line 67](../../../Mathematics/Algebra/Quaternions.v#L67) · definition

```text
∏ (R : CommutativeRing) (x y : ComplexNumbers.ring R),
ComplexNumbers.conjugate R (CommutativeRing.add (ComplexNumbers.ring R) x y) =
CommutativeRing.add (ComplexNumbers.ring R) (ComplexNumbers.conjugate R x)
  (ComplexNumbers.conjugate R y)
```

### Hamilton.bar_neg

[Line 69](../../../Mathematics/Algebra/Quaternions.v#L69) · definition

```text
∏ (R : CommutativeRing) (x : ComplexNumbers.ring R),
ComplexNumbers.conjugate R (CommutativeRing.neg (ComplexNumbers.ring R) x) =
CommutativeRing.neg (ComplexNumbers.ring R) (ComplexNumbers.conjugate R x)
```

### Hamilton.add_comm

[Line 83](../../../Mathematics/Algebra/Quaternions.v#L83) · definition

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Hamilton.add R x y = Hamilton.add R y x
```

### Hamilton.add_assoc

[Line 85](../../../Mathematics/Algebra/Quaternions.v#L85) · definition

```text
∏ (R : CommutativeRing) (x y z : Quaternion R),
Hamilton.add R (Hamilton.add R x y) z = Hamilton.add R x (Hamilton.add R y z)
```

### Hamilton.add_zero

[Line 87](../../../Mathematics/Algebra/Quaternions.v#L87) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R), Hamilton.add R x (Hamilton.zero R) = x
```

### Hamilton.add_neg

[Line 89](../../../Mathematics/Algebra/Quaternions.v#L89) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R),
Hamilton.add R x (Hamilton.neg R x) = Hamilton.zero R
```

### Hamilton.mul_assoc

[Line 91](../../../Mathematics/Algebra/Quaternions.v#L91) · definition

```text
∏ (R : CommutativeRing) (x y z : Quaternion R),
Hamilton.mul R (Hamilton.mul R x y) z = Hamilton.mul R x (Hamilton.mul R y z)
```

### Hamilton.mul_one

[Line 93](../../../Mathematics/Algebra/Quaternions.v#L93) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R), Hamilton.mul R x (Hamilton.one R) = x
```

### Hamilton.one_mul

[Line 95](../../../Mathematics/Algebra/Quaternions.v#L95) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R), Hamilton.mul R (Hamilton.one R) x = x
```

### Hamilton.distrib_left

[Line 97](../../../Mathematics/Algebra/Quaternions.v#L97) · definition

```text
∏ (R : CommutativeRing) (x y z : Quaternion R),
Hamilton.mul R x (Hamilton.add R y z) =
Hamilton.add R (Hamilton.mul R x y) (Hamilton.mul R x z)
```

### Hamilton.distrib_right

[Line 99](../../../Mathematics/Algebra/Quaternions.v#L99) · definition

```text
∏ (R : CommutativeRing) (x y z : Quaternion R),
Hamilton.mul R (Hamilton.add R x y) z =
Hamilton.add R (Hamilton.mul R x z) (Hamilton.mul R y z)
```

### Hamilton.ring

[Line 101](../../../Mathematics/Algebra/Quaternions.v#L101) · definition

```text
CommutativeRing → Ring
```

### Hamilton.embedding_add

[Line 108](../../../Mathematics/Algebra/Quaternions.v#L108) · definition

```text
∏ (R : CommutativeRing) (x y : ComplexNumbers.ring R),
Hamilton.of_complex R (CommutativeRing.add (ComplexNumbers.ring R) x y) =
Hamilton.add R (Hamilton.of_complex R x) (Hamilton.of_complex R y)
```

### Hamilton.embedding_neg

[Line 110](../../../Mathematics/Algebra/Quaternions.v#L110) · definition

```text
∏ (R : CommutativeRing) (x : ComplexNumbers.ring R),
Hamilton.of_complex R (CommutativeRing.neg (ComplexNumbers.ring R) x) =
Hamilton.neg R (Hamilton.of_complex R x)
```

### Hamilton.embedding_mul

[Line 112](../../../Mathematics/Algebra/Quaternions.v#L112) · definition

```text
∏ (R : CommutativeRing) (x y : ComplexNumbers.ring R),
Hamilton.of_complex R (CommutativeRing.mul (ComplexNumbers.ring R) x y) =
Hamilton.mul R (Hamilton.of_complex R x) (Hamilton.of_complex R y)
```

### Hamilton.ij

[Line 114](../../../Mathematics/Algebra/Quaternions.v#L114) · definition

```text
∏ R : CommutativeRing, Hamilton.mul R (Hamilton.i R) (Hamilton.j R) = Hamilton.k R
```

### Hamilton.ji

[Line 116](../../../Mathematics/Algebra/Quaternions.v#L116) · definition

```text
∏ R : CommutativeRing,
Hamilton.mul R (Hamilton.j R) (Hamilton.i R) = Hamilton.neg R (Hamilton.k R)
```

### Hamilton.i_squared

[Line 118](../../../Mathematics/Algebra/Quaternions.v#L118) · definition

```text
∏ R : CommutativeRing,
Hamilton.mul R (Hamilton.i R) (Hamilton.i R) = Hamilton.neg R (Hamilton.one R)
```

### Hamilton.involution

[Line 120](../../../Mathematics/Algebra/Quaternions.v#L120) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R),
Hamilton.conjugate R (Hamilton.conjugate R x) = x
```

### Hamilton.conjugate_add

[Line 122](../../../Mathematics/Algebra/Quaternions.v#L122) · definition

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Hamilton.conjugate R (Hamilton.add R x y) =
Hamilton.add R (Hamilton.conjugate R x) (Hamilton.conjugate R y)
```

### Hamilton.conjugate_mul

[Line 124](../../../Mathematics/Algebra/Quaternions.v#L124) · definition

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Hamilton.conjugate R (Hamilton.mul R x y) =
Hamilton.mul R (Hamilton.conjugate R y) (Hamilton.conjugate R x)
```

### Hamilton.central

[Line 126](../../../Mathematics/Algebra/Quaternions.v#L126) · definition

```text
∏ (R : CommutativeRing) (x : R) (y : Quaternion R),
Hamilton.mul R (Hamilton.scalar R x) y = Hamilton.mul R y (Hamilton.scalar R x)
```

### Hamilton.scalar_mul

[Line 128](../../../Mathematics/Algebra/Quaternions.v#L128) · definition

```text
∏ (R : CommutativeRing) (x y : R),
Hamilton.scalar R (CommutativeRing.mul R x y) =
Hamilton.mul R (Hamilton.scalar R x) (Hamilton.scalar R y)
```

### Hamilton.sum_norms

[Line 130](../../../Mathematics/Algebra/Quaternions.v#L130) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R),
CommutativeRing.add (ComplexNumbers.ring R)
  (CommutativeRing.mul (ComplexNumbers.ring R) (Quaternion.first x)
     (ComplexNumbers.conjugate R (Quaternion.first x)))
  (CommutativeRing.mul (ComplexNumbers.ring R) (Quaternion.second x)
     (ComplexNumbers.conjugate R (Quaternion.second x))) =
ComplexNumbers.scalar R (Hamilton.norm_squared R x)
```

### Hamilton.norm_product

[Line 135](../../../Mathematics/Algebra/Quaternions.v#L135) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R),
Hamilton.mul R x (Hamilton.conjugate R x) =
Hamilton.scalar R (Hamilton.norm_squared R x)
```

### Hamilton.product_norm

[Line 142](../../../Mathematics/Algebra/Quaternions.v#L142) · definition

```text
∏ (R : CommutativeRing) (x : Quaternion R),
Hamilton.mul R (Hamilton.conjugate R x) x =
Hamilton.scalar R (Hamilton.norm_squared R x)
```

### Hamilton.norm_mul

[Line 149](../../../Mathematics/Algebra/Quaternions.v#L149) · definition

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Hamilton.norm_squared R (Hamilton.mul R x y) =
CommutativeRing.mul R (Hamilton.norm_squared R x) (Hamilton.norm_squared R y)
```

### Hamilton.norm_nonnegative

[Line 162](../../../Mathematics/Algebra/Quaternions.v#L162) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Quaternion R, Squares.nonnegative P (Hamilton.norm_squared R x)
```

### Hamilton.definite

[Line 165](../../../Mathematics/Algebra/Quaternions.v#L165) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Quaternion R,
  Hamilton.norm_squared R x = CommutativeRing.zero R → x = Hamilton.zero R
```

### Hamilton.noncommutative

[Line 175](../../../Mathematics/Algebra/Quaternions.v#L175) · definition

```text
∏ R : CommutativeRing,
PositiveCone R
→ Hamilton.mul R (Hamilton.i R) (Hamilton.j R) =
  Hamilton.mul R (Hamilton.j R) (Hamilton.i R) → 0
```

### Hamilton.reciprocal

[Line 185](../../../Mathematics/Algebra/Quaternions.v#L185) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ FieldStructure R
  → ∏ x : Quaternion R,
    unequal x (Hamilton.zero R) → Divisibility.unit R (Hamilton.norm_squared R x)
```

### Hamilton.inverse

[Line 187](../../../Mathematics/Algebra/Quaternions.v#L187) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ FieldStructure R → ∏ x : Quaternion R, unequal x (Hamilton.zero R) → Quaternion R
```

### Hamilton.inverse_right

[Line 189](../../../Mathematics/Algebra/Quaternions.v#L189) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (L : LinearOrderStructure P)
(K : FieldStructure R) (x : Quaternion R) (h : unequal x (Hamilton.zero R)),
Hamilton.mul R x (Hamilton.inverse R P L K x h) = Hamilton.one R
```

### Hamilton.inverse_left

[Line 192](../../../Mathematics/Algebra/Quaternions.v#L192) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (L : LinearOrderStructure P)
(K : FieldStructure R) (x : Quaternion R) (h : unequal x (Hamilton.zero R)),
Hamilton.mul R (Hamilton.inverse R P L K x h) x = Hamilton.one R
```

## Structures and generated fields

### Quaternion.Quaternion

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · inductive

```text
CommutativeRing → Type
```

### Quaternion.Build_Quaternion

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · constructor

```text
∏ R : CommutativeRing, Complex R → Complex R → Quaternion R
```

### Quaternion.Quaternion_rect

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ (R : CommutativeRing) (P : Quaternion R → Type),
(∏ first second : Complex R,
 P {| Quaternion.first := first; Quaternion.second := second |})
→ ∏ q : Quaternion R, P q
```

### Quaternion.Quaternion_ind

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ (R : CommutativeRing) (P : Quaternion R → Prop),
(∏ first second : Complex R,
 P {| Quaternion.first := first; Quaternion.second := second |})
→ ∏ q : Quaternion R, P q
```

### Quaternion.Quaternion_rec

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ (R : CommutativeRing) (P : Quaternion R → Set),
(∏ first second : Complex R,
 P {| Quaternion.first := first; Quaternion.second := second |})
→ ∏ q : Quaternion R, P q
```

### Quaternion.Quaternion_sind

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ (R : CommutativeRing) (P : Quaternion R → SProp),
(∏ first second : Complex R,
 P {| Quaternion.first := first; Quaternion.second := second |})
→ ∏ q : Quaternion R, P q
```

### Quaternion.first

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ {R : CommutativeRing}, Quaternion R → Complex R
```

### Quaternion.second

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ {R : CommutativeRing}, Quaternion R → Complex R
```

### Quaternion.first_pred

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ R : CommutativeRing, Complex R → Type
```

### Quaternion.pred

[Line 8](../../../Mathematics/Algebra/Quaternions.v#L8) · definition

```text
∏ R : CommutativeRing, Complex R → Type
```

## Notation in context

[Line 16](../../../Mathematics/Algebra/Quaternions.v#L16) · `Local Notation C := (ComplexNumbers.ring R).`

[Line 17](../../../Mathematics/Algebra/Quaternions.v#L17) · `Local Notation H := (Quaternion R).`

[Line 18](../../../Mathematics/Algebra/Quaternions.v#L18) · `Local Notation mk := (@Quaternion.Build_Quaternion R).`

[Line 19](../../../Mathematics/Algebra/Quaternions.v#L19) · `Local Notation a := Quaternion.first.`

[Line 20](../../../Mathematics/Algebra/Quaternions.v#L20) · `Local Notation b := Quaternion.second.`

[Line 21](../../../Mathematics/Algebra/Quaternions.v#L21) · `Local Notation plus := (CommutativeRing.add C).`

[Line 22](../../../Mathematics/Algebra/Quaternions.v#L22) · `Local Notation times := (CommutativeRing.mul C).`

[Line 23](../../../Mathematics/Algebra/Quaternions.v#L23) · `Local Notation opp := (CommutativeRing.neg C).`

[Line 24](../../../Mathematics/Algebra/Quaternions.v#L24) · `Local Notation O := (CommutativeRing.zero C).`

[Line 25](../../../Mathematics/Algebra/Quaternions.v#L25) · `Local Notation I := (CommutativeRing.one C).`

[Line 26](../../../Mathematics/Algebra/Quaternions.v#L26) · `Local Notation bar := (ComplexNumbers.conjugate R).`

[Line 27](../../../Mathematics/Algebra/Quaternions.v#L27) · `Local Notation inc := (ComplexNumbers.scalar R).`

[Line 28](../../../Mathematics/Algebra/Quaternions.v#L28) · `Local Notation sq := (ComplexNumbers.norm_squared R).`

[Line 29](../../../Mathematics/Algebra/Quaternions.v#L29) · `Local Notation radd := (CommutativeRing.add R).`

[Line 30](../../../Mathematics/Algebra/Quaternions.v#L30) · `Local Notation rmul := (CommutativeRing.mul R).`
