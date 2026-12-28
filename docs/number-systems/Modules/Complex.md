# Complex

[A square root of minus one](../Complex.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Algebra/Complex.v)

```text
Require Import HoTTM.Mathematics.Algebra.Complex.
```

## Definitions and results

### ComplexNumbers.ext

[Line 24](../../../Mathematics/Algebra/Complex.v#L24) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
Complex.re x = Complex.re y → Complex.im x = Complex.im y → x = y
```

### ComplexNumbers.carrier_set

[Line 29](../../../Mathematics/Algebra/Complex.v#L29) · definition

```text
∏ R : CommutativeRing, is_set (Complex R)
```

### ComplexNumbers.scalar

[Line 37](../../../Mathematics/Algebra/Complex.v#L37) · definition

```text
∏ R : CommutativeRing, R → Complex R
```

### ComplexNumbers.zero

[Line 38](../../../Mathematics/Algebra/Complex.v#L38) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.one

[Line 39](../../../Mathematics/Algebra/Complex.v#L39) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.i

[Line 40](../../../Mathematics/Algebra/Complex.v#L40) · definition

```text
∏ R : CommutativeRing, Complex R
```

### ComplexNumbers.add

[Line 41](../../../Mathematics/Algebra/Complex.v#L41) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R → Complex R
```

### ComplexNumbers.neg

[Line 42](../../../Mathematics/Algebra/Complex.v#L42) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R
```

### ComplexNumbers.mul

[Line 43](../../../Mathematics/Algebra/Complex.v#L43) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R → Complex R
```

### ComplexNumbers.conjugate

[Line 46](../../../Mathematics/Algebra/Complex.v#L46) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R
```

### ComplexNumbers.norm_squared

[Line 47](../../../Mathematics/Algebra/Complex.v#L47) · definition

```text
∏ R : CommutativeRing, Complex R → R
```

### ComplexNumbers.injective

[Line 48](../../../Mathematics/Algebra/Complex.v#L48) · definition

```text
∏ (R : CommutativeRing) (x y : R),
ComplexNumbers.scalar R x = ComplexNumbers.scalar R y → x = y
```

### ComplexNumbers.add_comm

[Line 52](../../../Mathematics/Algebra/Complex.v#L52) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.add R x y = ComplexNumbers.add R y x
```

### ComplexNumbers.add_assoc

[Line 54](../../../Mathematics/Algebra/Complex.v#L54) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.add R (ComplexNumbers.add R x y) z =
ComplexNumbers.add R x (ComplexNumbers.add R y z)
```

### ComplexNumbers.add_zero

[Line 56](../../../Mathematics/Algebra/Complex.v#L56) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.add R x (ComplexNumbers.zero R) = x
```

### ComplexNumbers.add_neg

[Line 58](../../../Mathematics/Algebra/Complex.v#L58) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.add R x (ComplexNumbers.neg R x) = ComplexNumbers.zero R
```

### ComplexNumbers.mul_comm

[Line 60](../../../Mathematics/Algebra/Complex.v#L60) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.mul R x y = ComplexNumbers.mul R y x
```

### ComplexNumbers.mul_assoc

[Line 62](../../../Mathematics/Algebra/Complex.v#L62) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.mul R (ComplexNumbers.mul R x y) z =
ComplexNumbers.mul R x (ComplexNumbers.mul R y z)
```

### ComplexNumbers.mul_one

[Line 64](../../../Mathematics/Algebra/Complex.v#L64) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.one R) = x
```

### ComplexNumbers.distrib

[Line 66](../../../Mathematics/Algebra/Complex.v#L66) · definition

```text
∏ (R : CommutativeRing) (x y z : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.add R y z) =
ComplexNumbers.add R (ComplexNumbers.mul R x y) (ComplexNumbers.mul R x z)
```

### ComplexNumbers.ring

[Line 69](../../../Mathematics/Algebra/Complex.v#L69) · definition

```text
CommutativeRing → CommutativeRing
```

### ComplexNumbers.scalar_mul

[Line 74](../../../Mathematics/Algebra/Complex.v#L74) · definition

```text
∏ (R : CommutativeRing) (x y : R),
ComplexNumbers.scalar R (CommutativeRing.mul R x y) =
ComplexNumbers.mul R (ComplexNumbers.scalar R x) (ComplexNumbers.scalar R y)
```

### ComplexNumbers.embedding

[Line 76](../../../Mathematics/Algebra/Complex.v#L76) · definition

```text
∏ R : CommutativeRing, RingHom R (ComplexNumbers.ring R)
```

### ComplexNumbers.i_squared

[Line 84](../../../Mathematics/Algebra/Complex.v#L84) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.mul R (ComplexNumbers.i R) (ComplexNumbers.i R) =
ComplexNumbers.neg R (ComplexNumbers.one R)
```

### ComplexNumbers.involution

[Line 86](../../../Mathematics/Algebra/Complex.v#L86) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.conjugate R x) = x
```

### ComplexNumbers.conjugate_add

[Line 88](../../../Mathematics/Algebra/Complex.v#L88) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.add R x y) =
ComplexNumbers.add R (ComplexNumbers.conjugate R x) (ComplexNumbers.conjugate R y)
```

### ComplexNumbers.conjugate_neg

[Line 90](../../../Mathematics/Algebra/Complex.v#L90) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.neg R x) =
ComplexNumbers.neg R (ComplexNumbers.conjugate R x)
```

### ComplexNumbers.conjugate_mul

[Line 92](../../../Mathematics/Algebra/Complex.v#L92) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.conjugate R (ComplexNumbers.mul R x y) =
ComplexNumbers.mul R (ComplexNumbers.conjugate R x) (ComplexNumbers.conjugate R y)
```

### ComplexNumbers.conjugate_scalar

[Line 94](../../../Mathematics/Algebra/Complex.v#L94) · definition

```text
∏ (R : CommutativeRing) (x : R),
ComplexNumbers.conjugate R (ComplexNumbers.scalar R x) = ComplexNumbers.scalar R x
```

### ComplexNumbers.conjugate_i

[Line 96](../../../Mathematics/Algebra/Complex.v#L96) · definition

```text
∏ R : CommutativeRing,
ComplexNumbers.conjugate R (ComplexNumbers.i R) =
ComplexNumbers.neg R (ComplexNumbers.i R)
```

### ComplexNumbers.norm_product

[Line 98](../../../Mathematics/Algebra/Complex.v#L98) · definition

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.mul R x (ComplexNumbers.conjugate R x) =
ComplexNumbers.scalar R (ComplexNumbers.norm_squared R x)
```

### ComplexNumbers.norm_mul

[Line 104](../../../Mathematics/Algebra/Complex.v#L104) · definition

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.norm_squared R (ComplexNumbers.mul R x y) =
CommutativeRing.mul R (ComplexNumbers.norm_squared R x)
  (ComplexNumbers.norm_squared R y)
```

### ComplexNumbers.norm_nonnegative

[Line 113](../../../Mathematics/Algebra/Complex.v#L113) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Complex R, Squares.nonnegative P (ComplexNumbers.norm_squared R x)
```

### ComplexNumbers.definite

[Line 115](../../../Mathematics/Algebra/Complex.v#L115) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : Complex R,
  ComplexNumbers.norm_squared R x = CommutativeRing.zero R
  → x = ComplexNumbers.zero R
```

### ComplexNumbers.invert

[Line 119](../../../Mathematics/Algebra/Complex.v#L119) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P
→ FieldStructure R
  → ∏ x : Complex R,
    unequal x (ComplexNumbers.zero R) → Divisibility.unit (ComplexNumbers.ring R) x
```

### ComplexNumbers.field

[Line 126](../../../Mathematics/Algebra/Complex.v#L126) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
LinearOrderStructure P → FieldStructure R → FieldStructure (ComplexNumbers.ring R)
```

## Structures and generated fields

### Complex.Complex

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · inductive

```text
CommutativeRing → Type
```

### Complex.Build_Complex

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · constructor

```text
∏ R : CommutativeRing, R → R → Complex R
```

### Complex.Complex_rect

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Type),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_ind

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Prop),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_rec

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → Set),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.Complex_sind

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ (R : CommutativeRing) (P : Complex R → SProp),
(∏ re im : R, P {| Complex.re := re; Complex.im := im |}) → ∏ c : Complex R, P c
```

### Complex.re

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ {R : CommutativeRing}, Complex R → R
```

### Complex.im

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ {R : CommutativeRing}, Complex R → R
```

### Complex.re_pred

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ R : CommutativeRing, R → Type
```

### Complex.pred

[Line 6](../../../Mathematics/Algebra/Complex.v#L6) · definition

```text
∏ R : CommutativeRing, R → Type
```

## Notation in context

[Line 14](../../../Mathematics/Algebra/Complex.v#L14) · `Local Notation C := (Complex R).`

[Line 15](../../../Mathematics/Algebra/Complex.v#L15) · `Local Notation mk := (@Complex.Build_Complex R).`

[Line 16](../../../Mathematics/Algebra/Complex.v#L16) · `Local Notation plus := (CommutativeRing.add R).`

[Line 17](../../../Mathematics/Algebra/Complex.v#L17) · `Local Notation times := (CommutativeRing.mul R).`

[Line 18](../../../Mathematics/Algebra/Complex.v#L18) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 19](../../../Mathematics/Algebra/Complex.v#L19) · `Local Notation O := (CommutativeRing.zero R).`

[Line 20](../../../Mathematics/Algebra/Complex.v#L20) · `Local Notation I := (CommutativeRing.one R).`

[Line 21](../../../Mathematics/Algebra/Complex.v#L21) · `Local Notation re := Complex.re.`

[Line 22](../../../Mathematics/Algebra/Complex.v#L22) · `Local Notation im := Complex.im.`
