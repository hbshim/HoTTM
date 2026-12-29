# Polarization

[From squared norms to the triangle inequality](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Norms.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v)

```text
Require Import HoTTM.Mathematics.Algebra.Polarization.
```

## Definitions and results

### Polarization.complex_dot

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L11) · definition

```text
∏ R : CommutativeRing, Complex R → Complex R → R
```

### Polarization.quaternion_dot

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L13) · definition

```text
∏ R : CommutativeRing, Quaternion R → Quaternion R → R
```

### Polarization.complex

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L15) · theorem

```text
∏ (R : CommutativeRing) (x y : Complex R),
ComplexNumbers.norm_squared R (ComplexNumbers.add R x y) =
CommutativeRing.add R
  (CommutativeRing.add R (ComplexNumbers.norm_squared R x)
     (ComplexNumbers.norm_squared R y))
  (CommutativeRing.add R (Polarization.complex_dot R x y)
     (Polarization.complex_dot R x y))
```

### Polarization.quaternion

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L22) · theorem

```text
∏ (R : CommutativeRing) (x y : Quaternion R),
Hamilton.norm_squared R (Hamilton.add R x y) =
CommutativeRing.add R
  (CommutativeRing.add R (Hamilton.norm_squared R x) (Hamilton.norm_squared R y))
  (CommutativeRing.add R (Polarization.quaternion_dot R x y)
     (Polarization.quaternion_dot R x y))
```

### Polarization.complex_conjugate

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L33) · theorem

```text
∏ (R : CommutativeRing) (x : Complex R),
ComplexNumbers.norm_squared R (ComplexNumbers.conjugate R x) =
ComplexNumbers.norm_squared R x
```

### Polarization.quaternion_conjugate

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L37) · theorem

```text
∏ (R : CommutativeRing) (x : Quaternion R),
Hamilton.norm_squared R (Hamilton.conjugate R x) = Hamilton.norm_squared R x
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L7) · `Local Notation add := (CommutativeRing.add R).`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L8) · `Local Notation mul := (CommutativeRing.mul R).`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L9) · `Local Notation c := (ComplexNumbers.norm_squared R).`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Polarization.v#L10) · `Local Notation h := (Hamilton.norm_squared R).`
