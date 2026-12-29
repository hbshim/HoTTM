# Complex

[A square root of minus one](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v)

```text
Require Import HoTTM.Mathematics.Algebra.Complex.
```

## Definitions and results

### ComplexNumbers.ext

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L24) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
Complex.re x = Complex.re y → Complex.im x = Complex.im y → x = y
```

### ComplexNumbers.carrier_set

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L29) · definition

```text
∏ R : CommutativeRing, is_set (Complex R)
```

### ComplexNumbers.scalar

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L37) · definition

```text
∏ R : CommutativeRing, R → Complex R
```

### ComplexNumbers.zero

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L38) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.one

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L39) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.i

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L40) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.add

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L41) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R → Complex R
```

### ComplexNumbers.neg

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L42) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R
```

### ComplexNumbers.mul

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L43) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R → Complex R
```

### ComplexNumbers.conjugate

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L47) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R
```

### ComplexNumbers.norm_squared

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L48) · definition

```text
∏ R : CommutativeRing, Complex R → R
```

### ComplexNumbers.injective

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L49) · definition

```text
∏ (R : CommutativeRing) (x y : R),
ComplexNumbers.scalar R x = ComplexNumbers.scalar R y → x = y
```

### ComplexNumbers.add_comm

[Line 53](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L53) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.add R x y = ComplexNumbers.add R y x
```

### ComplexNumbers.add_assoc

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L55) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.add R (ComplexNumbers.add R x y) z =
ComplexNumbers.add R x (ComplexNumbers.add R y z)
```

### ComplexNumbers.add_zero

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L57) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.add R x (ComplexNumbers.zero R) = x
```

### ComplexNumbers.add_neg

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L59) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.add R x (ComplexNumbers.neg R x) = ComplexNumbers.zero R
```

### ComplexNumbers.mul_comm

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L61) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.mul R x y = ComplexNumbers.mul R y x
```

### ComplexNumbers.mul_assoc

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L63) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.mul R (ComplexNumbers.mul R x y) z =
ComplexNumbers.mul R x (ComplexNumbers.mul R y z)
```

### ComplexNumbers.mul_one

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L65) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.one R) = x
```

### ComplexNumbers.distrib

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L67) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.add R y z) =
ComplexNumbers.add R (ComplexNumbers.mul R x y) (ComplexNumbers.mul R x z)
```

### ComplexNumbers.ring

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L70) · definition

```text
CommutativeRing → CommutativeRing
```

### ComplexNumbers.scalar_mul

[Line 75](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L75) · definition

```text
∏ (R : CommutativeRing) (x y : R),
ComplexNumbers.scalar R (CommutativeRing.mul R x y) =
ComplexNumbers.mul R (ComplexNumbers.scalar R x) (ComplexNumbers.scalar R y)
```

### ComplexNumbers.embedding

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L77) · definition

```text
∏ R : CommutativeRing, RingHom R (ComplexNumbers.ring R)
```

### ComplexNumbers.i_squared

[Line 86](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L86) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.mul R (ComplexNumbers.i R) (ComplexNumbers.i R) =
ComplexNumbers.neg R (ComplexNumbers.one R)
```

### ComplexNumbers.involution

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L88) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.conjugate R x) = x
```

### ComplexNumbers.conjugate_add

[Line 90](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L90) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.add R x y) =
ComplexNumbers.add R (ComplexNumbers.conjugate R x) (ComplexNumbers.conjugate R y)
```

### ComplexNumbers.conjugate_neg

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L92) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.neg R x) =
ComplexNumbers.neg R (ComplexNumbers.conjugate R x)
```

### ComplexNumbers.conjugate_mul

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L94) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.mul R x y) =
ComplexNumbers.mul R (ComplexNumbers.conjugate R x) (ComplexNumbers.conjugate R y)
```

### ComplexNumbers.conjugate_scalar

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L96) · definition

```text
∏ (R : CommutativeRing) (x : R),
ComplexNumbers.conjugate R (ComplexNumbers.scalar R x) = ComplexNumbers.scalar R x
```

### ComplexNumbers.conjugate_i

[Line 98](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L98) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.conjugate R (ComplexNumbers.i R) =
ComplexNumbers.neg R (ComplexNumbers.i R)
```

### ComplexNumbers.norm_product

[Line 100](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L100) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.conjugate R x) =
ComplexNumbers.scalar R (ComplexNumbers.norm_squared R x)
```

### ComplexNumbers.norm_mul

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L107) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.norm_squared R (ComplexNumbers.mul R x y) =
CommutativeRing.mul R (ComplexNumbers.norm_squared R x)
  (ComplexNumbers.norm_squared R y)
```

### ComplexNumbers.norm_nonnegative

[Line 116](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L116) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Complex R, Squares.nonnegative P (ComplexNumbers.norm_squared R x)
```

### ComplexNumbers.definite

[Line 118](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L118) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Complex R,
  ComplexNumbers.norm_squared R x = CommutativeRing.zero R
  → x = ComplexNumbers.zero R
```

### ComplexNumbers.invert

[Line 122](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L122) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ FieldStructure R
  → ∏ x : Complex R,
    unequal x (ComplexNumbers.zero R) → Divisibility.unit (ComplexNumbers.ring R) x
```

### ComplexNumbers.field

[Line 130](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L130) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P → FieldStructure R → FieldStructure (ComplexNumbers.ring R)
```

## Structures and generated fields

### Complex.Complex

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · inductive

```text
CommutativeRing → Type
```

### Complex.Build_Complex

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · constructor

```text
∏ R : CommutativeRing, R → R → Complex R
```

### Complex.Complex_rect

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Type),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_ind

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Prop),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_rec

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Set),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_sind

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → SProp),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.re

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ {R : CommutativeRing}, Complex R → R
```

### Complex.im

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ {R : CommutativeRing}, Complex R → R
```

### Complex.re_pred

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ R : CommutativeRing, R → Type
```

### Complex.pred

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ R : CommutativeRing, R → Type
```

## Notation in context

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L14) · `Local Notation C := (Complex R).`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L15) · `Local Notation mk := (@Complex.Build_Complex R).`

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L16) · `Local Notation plus := (CommutativeRing.add R).`

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L17) · `Local Notation times := (CommutativeRing.mul R).`

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L18) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L19) · `Local Notation O := (CommutativeRing.zero R).`

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L20) · `Local Notation I := (CommutativeRing.one R).`

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L21) · `Local Notation re := Complex.re.`

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Complex.v#L22) · `Local Notation im := Complex.im.`
