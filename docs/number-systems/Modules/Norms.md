# Norms

[From squared norms to the triangle inequality](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v)

```text
Require Import HoTTM.Mathematics.Analysis.Norms.
```

## Definitions and results

### ComplexNorm.norm

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L19) · definition

```text
Complex R → D
```

### ComplexNorm.squared_nonnegative

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L20) · definition

```text
∏ x : Complex R, nn (ComplexNumbers.norm_squared R x)
```

### ComplexNorm.positive_or_zero

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L22) · definition

```text
∏ x : Complex R, nn (ComplexNorm.norm x)
```

### ComplexNorm.squared

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L23) · definition

```text
∏ x : Complex R,
M (ComplexNorm.norm x) (ComplexNorm.norm x) = ComplexNumbers.norm_squared R x
```

### ComplexNorm.definite

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L25) · definition

```text
∏ x : Complex R, ComplexNorm.norm x = zero → x = ComplexNumbers.zero R
```

### ComplexNorm.conjugate

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L28) · definition

```text
∏ x : Complex R,
ComplexNorm.norm (ComplexNumbers.conjugate R x) = ComplexNorm.norm x
```

### ComplexNorm.product

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L30) · definition

```text
∏ x y : Complex R,
ComplexNorm.norm (ComplexNumbers.mul R x y) =
M (ComplexNorm.norm x) (ComplexNorm.norm y)
```

### ComplexNorm.real_part

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L33) · definition

```text
∏ x : Complex R, le (Complex.re x) (ComplexNorm.norm x)
```

### ComplexNorm.triangle

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L36) · theorem

```text
∏ x y : Complex R,
le (ComplexNorm.norm (ComplexNumbers.add R x y))
  (add (ComplexNorm.norm x) (ComplexNorm.norm y))
```

### QuaternionNorm.norm

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L52) · definition

```text
Quaternion R → D
```

### QuaternionNorm.squared_nonnegative

[Line 53](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L53) · definition

```text
∏ x : Quaternion R, nn (Hamilton.norm_squared R x)
```

### QuaternionNorm.positive_or_zero

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L55) · definition

```text
∏ x : Quaternion R, nn (QuaternionNorm.norm x)
```

### QuaternionNorm.squared

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L56) · definition

```text
∏ x : Quaternion R,
M (QuaternionNorm.norm x) (QuaternionNorm.norm x) = Hamilton.norm_squared R x
```

### QuaternionNorm.definite

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L58) · definition

```text
∏ x : Quaternion R, QuaternionNorm.norm x = zero → x = Hamilton.zero R
```

### QuaternionNorm.conjugate

[Line 61](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L61) · definition

```text
∏ x : Quaternion R,
QuaternionNorm.norm (Hamilton.conjugate R x) = QuaternionNorm.norm x
```

### QuaternionNorm.product

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L63) · definition

```text
∏ x y : Quaternion R,
QuaternionNorm.norm (Hamilton.mul R x y) =
M (QuaternionNorm.norm x) (QuaternionNorm.norm y)
```

### QuaternionNorm.real_part

[Line 66](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L66) · definition

```text
∏ x : Quaternion R, le (Complex.re (Quaternion.first x)) (QuaternionNorm.norm x)
```

### QuaternionNorm.triangle

[Line 71](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L71) · theorem

```text
∏ x y : Quaternion R,
le (QuaternionNorm.norm (Hamilton.add R x y))
  (add (QuaternionNorm.norm x) (QuaternionNorm.norm y))
```

## Notation in context

[Line 5](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L5) · `Local Notation D := Dedekind.Real.Real.`

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L6) · `Local Notation R := RealRing.ring.`

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L7) · `Local Notation P := RealOrder.cone.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L8) · `Local Notation T := RealOrder.linear.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L9) · `Local Notation M := RealRing.mul.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L10) · `Local Notation nn := PositiveProduct.nonnegative.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L11) · `Local Notation le := Dedekind.le.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L14) · `Local Notation C := (Complex R).`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L15) · `Local Notation sq := (ComplexNumbers.norm_squared R).`

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L16) · `Local Notation bar := (ComplexNumbers.conjugate R).`

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L17) · `Local Notation mul := (ComplexNumbers.mul R).`

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L47) · `Local Notation H := (Quaternion R).`

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L48) · `Local Notation sq := (Hamilton.norm_squared R).`

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L49) · `Local Notation bar := (Hamilton.conjugate R).`

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Norms.v#L50) · `Local Notation mul := (Hamilton.mul R).`
