# Norms

[From squared norms to the triangle inequality](../Norms.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Norms.v)

```text
Require Import HoTTM.Mathematics.Analysis.Norms.
```

## Definitions and results

### ComplexNorm.norm

[Line 18](../../../Mathematics/Analysis/Norms.v#L18) · definition

```text
Complex R → D
```

### ComplexNorm.squared_nonnegative

[Line 19](../../../Mathematics/Analysis/Norms.v#L19) · definition

```text
∏ x : Complex R, nn (ComplexNumbers.norm_squared R x)
```

### ComplexNorm.positive_or_zero

[Line 21](../../../Mathematics/Analysis/Norms.v#L21) · definition

```text
∏ x : Complex R, nn (ComplexNorm.norm x)
```

### ComplexNorm.squared

[Line 22](../../../Mathematics/Analysis/Norms.v#L22) · definition

```text
∏ x : Complex R,
M (ComplexNorm.norm x) (ComplexNorm.norm x) = ComplexNumbers.norm_squared R x
```

### ComplexNorm.definite

[Line 23](../../../Mathematics/Analysis/Norms.v#L23) · definition

```text
∏ x : Complex R, ComplexNorm.norm x = zero → x = ComplexNumbers.zero R
```

### ComplexNorm.conjugate

[Line 25](../../../Mathematics/Analysis/Norms.v#L25) · definition

```text
∏ x : Complex R,
ComplexNorm.norm (ComplexNumbers.conjugate R x) = ComplexNorm.norm x
```

### ComplexNorm.product

[Line 26](../../../Mathematics/Analysis/Norms.v#L26) · definition

```text
∏ x y : Complex R,
ComplexNorm.norm (ComplexNumbers.mul R x y) =
M (ComplexNorm.norm x) (ComplexNorm.norm y)
```

### ComplexNorm.real_part

[Line 29](../../../Mathematics/Analysis/Norms.v#L29) · definition

```text
∏ x : Complex R, le (Complex.re x) (ComplexNorm.norm x)
```

### ComplexNorm.triangle

[Line 31](../../../Mathematics/Analysis/Norms.v#L31) · theorem

```text
∏ x y : Complex R,
le (ComplexNorm.norm (ComplexNumbers.add R x y))
  (add (ComplexNorm.norm x) (ComplexNorm.norm y))
```

### QuaternionNorm.norm

[Line 46](../../../Mathematics/Analysis/Norms.v#L46) · definition

```text
Quaternion R → D
```

### QuaternionNorm.squared_nonnegative

[Line 47](../../../Mathematics/Analysis/Norms.v#L47) · definition

```text
∏ x : Quaternion R, nn (Hamilton.norm_squared R x)
```

### QuaternionNorm.positive_or_zero

[Line 49](../../../Mathematics/Analysis/Norms.v#L49) · definition

```text
∏ x : Quaternion R, nn (QuaternionNorm.norm x)
```

### QuaternionNorm.squared

[Line 50](../../../Mathematics/Analysis/Norms.v#L50) · definition

```text
∏ x : Quaternion R,
M (QuaternionNorm.norm x) (QuaternionNorm.norm x) = Hamilton.norm_squared R x
```

### QuaternionNorm.definite

[Line 51](../../../Mathematics/Analysis/Norms.v#L51) · definition

```text
∏ x : Quaternion R, QuaternionNorm.norm x = zero → x = Hamilton.zero R
```

### QuaternionNorm.conjugate

[Line 53](../../../Mathematics/Analysis/Norms.v#L53) · definition

```text
∏ x : Quaternion R,
QuaternionNorm.norm (Hamilton.conjugate R x) = QuaternionNorm.norm x
```

### QuaternionNorm.product

[Line 54](../../../Mathematics/Analysis/Norms.v#L54) · definition

```text
∏ x y : Quaternion R,
QuaternionNorm.norm (Hamilton.mul R x y) =
M (QuaternionNorm.norm x) (QuaternionNorm.norm y)
```

### QuaternionNorm.real_part

[Line 57](../../../Mathematics/Analysis/Norms.v#L57) · definition

```text
∏ x : Quaternion R, le (Complex.re (Quaternion.first x)) (QuaternionNorm.norm x)
```

### QuaternionNorm.triangle

[Line 61](../../../Mathematics/Analysis/Norms.v#L61) · theorem

```text
∏ x y : Quaternion R,
le (QuaternionNorm.norm (Hamilton.add R x y))
  (add (QuaternionNorm.norm x) (QuaternionNorm.norm y))
```

## Notation in context

[Line 5](../../../Mathematics/Analysis/Norms.v#L5) · `Local Notation D := Dedekind.Real.Real.`

[Line 6](../../../Mathematics/Analysis/Norms.v#L6) · `Local Notation R := RealRing.ring.`

[Line 7](../../../Mathematics/Analysis/Norms.v#L7) · `Local Notation P := RealOrder.cone.`

[Line 8](../../../Mathematics/Analysis/Norms.v#L8) · `Local Notation T := RealOrder.linear.`

[Line 9](../../../Mathematics/Analysis/Norms.v#L9) · `Local Notation M := RealRing.mul.`

[Line 10](../../../Mathematics/Analysis/Norms.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](../../../Mathematics/Analysis/Norms.v#L11) · `Local Notation le := Dedekind.le.`

[Line 14](../../../Mathematics/Analysis/Norms.v#L14) · `Local Notation C := (Complex R).`

[Line 15](../../../Mathematics/Analysis/Norms.v#L15) · `Local Notation sq := (ComplexNumbers.norm_squared R).`

[Line 16](../../../Mathematics/Analysis/Norms.v#L16) · `Local Notation bar := (ComplexNumbers.conjugate R).`

[Line 17](../../../Mathematics/Analysis/Norms.v#L17) · `Local Notation mul := (ComplexNumbers.mul R).`

[Line 42](../../../Mathematics/Analysis/Norms.v#L42) · `Local Notation H := (Quaternion R).`

[Line 43](../../../Mathematics/Analysis/Norms.v#L43) · `Local Notation sq := (Hamilton.norm_squared R).`

[Line 44](../../../Mathematics/Analysis/Norms.v#L44) · `Local Notation bar := (Hamilton.conjugate R).`

[Line 45](../../../Mathematics/Analysis/Norms.v#L45) · `Local Notation mul := (Hamilton.mul R).`
