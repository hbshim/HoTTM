# NumberSystems

[Working across number systems](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Tower.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v)

```text
Require Import HoTTM.Mathematics.NumberSystems.
```

## Definitions and results

### NumberLine.of_rational

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L12) · definition

```text
ℚ → ℝ
```

### NumberLine.of_integer

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L13) · definition

```text
ℤ → ℝ
```

### NumberLine.of_natural

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L14) · definition

```text
ℕ → ℝ
```

### NumberLine.complex

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L15) · definition

```text
ℝ → ℂ
```

### NumberLine.quaternion

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L16) · definition

```text
ℂ → ℍ
```

### NumberLine.scalar

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L17) · definition

```text
ℝ → ℍ
```

### NumberLine.coherent

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L18) · definition

```text
∏ x : ℝ, NumberLine.quaternion (NumberLine.complex x) = NumberLine.scalar x
```

### NumberLine.project

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L19) · definition

```text
∏ n : ℕ,
Complex.re
  (Quaternion.first
     (NumberLine.quaternion (NumberLine.complex (NumberLine.of_natural n)))) =
Dedekind.rational n
```

### NumberLine.complex_ring

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L22) · definition

```text
CommutativeRing
```

### NumberLine.complex_field

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L23) · definition

```text
FieldStructure (ComplexNumbers.ring R)
```

### NumberLine.quaternion_ring

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L24) · definition

```text
Ring
```

### NumberLine.complex_inverse

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L25) · definition

```text
∏ x : ℂ, unequal x 0%complex → ComplexNumbers.ring R
```

### NumberLine.quaternion_inverse

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L27) · definition

```text
∏ x : ℍ, unequal x 0%quaternion → ℍ
```

### NumberLine.inverse_left

[Line 28](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L28) · definition

```text
∏ (x : ℍ) (h : unequal x 0%quaternion),
(Hamilton.inverse R RealOrder.cone RealOrder.linear RealField.field x h * x)%quaternion =
1%quaternion
```

### NumberLine.inverse_right

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L29) · definition

```text
∏ (x : ℍ) (h : unequal x 0%quaternion),
(x * Hamilton.inverse R RealOrder.cone RealOrder.linear RealField.field x h)%quaternion =
1%quaternion
```

### NumberLine.i

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L30) · definition

```text
ℂ
```

### NumberLine.j

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L31) · definition

```text
ℍ
```

### NumberLine.k

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L32) · definition

```text
ℍ
```

## Notation in context

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L6) · `Local Notation R := RealRing.ring.`

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L7) · `Notation "'ℝ'" := Dedekind.Real.Real : type_scope.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L8) · `Notation "'ℂ'" := (Complex R) : type_scope.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L9) · `Notation "'ℍ'" := (Quaternion R) : type_scope.`

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L37) · `Infix "+" := CutAddition.add : real_scope.`

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L38) · `Notation "- x" := (CutAddition.neg x) : real_scope.`

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L39) · `Infix "-" := Differences.sub : real_scope.`

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L40) · `Infix "*" := RealRing.mul : real_scope.`

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L41) · `Notation "0" := CutAddition.zero : real_scope.`

[Line 42](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L42) · `Notation "1" := CutAddition.one : real_scope.`

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L43) · `Infix "<" := Dedekind.lt : real_scope.`

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L44) · `Infix "≤" := Dedekind.le : real_scope.`

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L48) · `Infix "+" := (ComplexNumbers.add R) : complex_scope.`

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L49) · `Notation "- x" := (ComplexNumbers.neg R x) : complex_scope.`

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L50) · `Infix "*" := (ComplexNumbers.mul R) : complex_scope.`

[Line 51](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L51) · `Notation "0" := (ComplexNumbers.zero R) : complex_scope.`

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L52) · `Notation "1" := (ComplexNumbers.one R) : complex_scope.`

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L56) · `Infix "+" := (Hamilton.add R) : quaternion_scope.`

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L57) · `Notation "- x" := (Hamilton.neg R x) : quaternion_scope.`

[Line 58](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L58) · `Infix "*" := (Hamilton.mul R) : quaternion_scope.`

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L59) · `Notation "0" := (Hamilton.zero R) : quaternion_scope.`

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/NumberSystems.v#L60) · `Notation "1" := (Hamilton.one R) : quaternion_scope.`
