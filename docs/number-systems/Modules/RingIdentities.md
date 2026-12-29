# RingIdentities

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v)

```text
Require Import HoTTM.Mathematics.Algebra.RingIdentities.
```

## Definitions and results

### RingIdentities.swap

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L14) · definition

```text
∏ (R : CommutativeRing) (x y z : R),
CommutativeRing.mul R x (CommutativeRing.mul R y z) =
CommutativeRing.mul R y (CommutativeRing.mul R x z)
```

### RingIdentities.add_swap

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L17) · definition

```text
∏ (R : CommutativeRing) (x y z : R),
CommutativeRing.add R x (CommutativeRing.add R y z) =
CommutativeRing.add R y (CommutativeRing.add R x z)
```

### RingIdentities.distrib_right

[Line 20](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L20) · definition

```text
∏ (R : CommutativeRing) (x y z : R),
CommutativeRing.mul R (CommutativeRing.add R x y) z =
CommutativeRing.add R (CommutativeRing.mul R x z) (CommutativeRing.mul R y z)
```

### RingIdentities.neg_zero

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L22) · definition

```text
∏ R : CommutativeRing,
CommutativeRing.neg R (CommutativeRing.zero R) = CommutativeRing.zero R
```

### RingIdentities.neg_neg

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L24) · definition

```text
∏ (R : CommutativeRing) (x : R),
CommutativeRing.neg R (CommutativeRing.neg R x) = x
```

### RingIdentities.neg_add

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L27) · definition

```text
∏ (R : CommutativeRing) (x y : R),
CommutativeRing.neg R (CommutativeRing.add R x y) =
CommutativeRing.add R (CommutativeRing.neg R x) (CommutativeRing.neg R y)
```

### RingIdentities.mul_neg

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L36) · definition

```text
∏ (R : CommutativeRing) (x y : R),
CommutativeRing.mul R x (CommutativeRing.neg R y) =
CommutativeRing.neg R (CommutativeRing.mul R x y)
```

### RingIdentities.neg_mul

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L43) · definition

```text
∏ (R : CommutativeRing) (x y : R),
CommutativeRing.mul R (CommutativeRing.neg R x) y =
CommutativeRing.neg R (CommutativeRing.mul R x y)
```

### RingIdentities.zero_mul

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L45) · definition

```text
∏ (R : CommutativeRing) (x : R),
CommutativeRing.mul R (CommutativeRing.zero R) x = CommutativeRing.zero R
```

## Notation in context

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L10) · `Local Notation add := (CommutativeRing.add R).`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L11) · `Local Notation mul := (CommutativeRing.mul R).`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L12) · `Local Notation neg := (CommutativeRing.neg R).`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/RingIdentities.v#L13) · `Local Notation zero := (CommutativeRing.zero R).`
