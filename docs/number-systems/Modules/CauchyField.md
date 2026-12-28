# CauchyField

[Comparing names and cuts](../Comparison.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/CauchyField.v)

```text
Require Import HoTTM.Mathematics.Analysis.CauchyField.
```

## Definitions and results

### CauchyField.e

[Line 11](../../../Mathematics/Analysis/CauchyField.v#L11) · definition

```text
Cauchy.Real.Real ≃ Dedekind.Real.Real
```

### CauchyField.s

[Line 15](../../../Mathematics/Analysis/CauchyField.v#L15) · definition

```text
is_set Cauchy.Real.Real
```

### CauchyField.ring

[Line 16](../../../Mathematics/Analysis/CauchyField.v#L16) · definition

```text
CommutativeRing
```

### CauchyField.field

[Line 17](../../../Mathematics/Analysis/CauchyField.v#L17) · definition

```text
FieldStructure (Reindex.ring CauchyField.s RealRing.ring CauchyField.e)
```

### CauchyField.cone

[Line 18](../../../Mathematics/Analysis/CauchyField.v#L18) · definition

```text
PositiveCone (Reindex.ring CauchyField.s RealRing.ring CauchyField.e)
```

### CauchyField.linear

[Line 19](../../../Mathematics/Analysis/CauchyField.v#L19) · definition

```text
LinearOrderStructure
  (Reindex.cone CauchyField.s RealRing.ring CauchyField.e RealOrder.cone)
```

### CauchyField.hom

[Line 21](../../../Mathematics/Analysis/CauchyField.v#L21) · definition

```text
RingHom (Reindex.ring CauchyField.s RealRing.ring CauchyField.e) RealRing.ring
```

### CauchyField.zero

[Line 22](../../../Mathematics/Analysis/CauchyField.v#L22) · definition

```text
CauchyField.ring
```

### CauchyField.one

[Line 23](../../../Mathematics/Analysis/CauchyField.v#L23) · definition

```text
CauchyField.ring
```

### CauchyField.add

[Line 24](../../../Mathematics/Analysis/CauchyField.v#L24) · definition

```text
CauchyField.ring → CauchyField.ring → CauchyField.ring
```

### CauchyField.neg

[Line 25](../../../Mathematics/Analysis/CauchyField.v#L25) · definition

```text
CauchyField.ring → CauchyField.ring
```

### CauchyField.mul

[Line 26](../../../Mathematics/Analysis/CauchyField.v#L26) · definition

```text
CauchyField.ring → CauchyField.ring → CauchyField.ring
```

### CauchyField.compare_add

[Line 27](../../../Mathematics/Analysis/CauchyField.v#L27) · definition

```text
∏ x y : Cauchy.Real.Real,
RealComparison.compare (CauchyField.add x y) =
CutAddition.add (RealComparison.compare x) (RealComparison.compare y)
```

### CauchyField.compare_mul

[Line 29](../../../Mathematics/Analysis/CauchyField.v#L29) · definition

```text
∏ x y : Cauchy.Real.Real,
RealComparison.compare (CauchyField.mul x y) =
RealRing.mul (RealComparison.compare x) (RealComparison.compare y)
```

### CauchyField.compare_neg

[Line 31](../../../Mathematics/Analysis/CauchyField.v#L31) · definition

```text
∏ x : Cauchy.Real.Real,
RealComparison.compare (CauchyField.neg x) =
CutAddition.neg (RealComparison.compare x)
```

### CauchyField.inverse

[Line 33](../../../Mathematics/Analysis/CauchyField.v#L33) · definition

```text
∏ x : Cauchy.Real.Real,
unequal x CauchyField.zero → Reindex.ring CauchyField.s RealRing.ring CauchyField.e
```

### CauchyField.compare_inverse

[Line 34](../../../Mathematics/Analysis/CauchyField.v#L34) · definition

```text
∏ (x : Cauchy.Real.Real) (p : unequal x CauchyField.zero)
(q : unequal (RealComparison.compare x) CutAddition.zero),
RealComparison.compare (CauchyField.inverse x p) =
RealField.inverse (RealComparison.compare x) q
```

### CauchyField.strict

[Line 39](../../../Mathematics/Analysis/CauchyField.v#L39) · definition

```text
∏ x y : Cauchy.Real.Real, Order.lt CauchyField.cone x y = Cauchy.lt x y
```

### CauchyField.weak

[Line 42](../../../Mathematics/Analysis/CauchyField.v#L42) · definition

```text
∏ x y : Cauchy.Real.Real, Order.le CauchyField.cone x y = Cauchy.le x y
```

### CauchyField.embedding

[Line 45](../../../Mathematics/Analysis/CauchyField.v#L45) · definition

```text
RingHom RationalScale.ring (Reindex.ring CauchyField.s RealRing.ring CauchyField.e)
```

### CauchyField.identification

[Line 48](../../../Mathematics/Analysis/CauchyField.v#L48) · definition

```text
Cauchy.Real.Real = Dedekind.Real.Real
```

### CauchyField.transport_add

[Line 49](../../../Mathematics/Analysis/CauchyField.v#L49) · definition

```text
transport (λ T : Type ↦ T → T → T) CauchyField.identification CauchyField.add =
CutAddition.add
```

### CauchyField.transport_mul

[Line 51](../../../Mathematics/Analysis/CauchyField.v#L51) · definition

```text
transport (λ T : Type ↦ T → T → T) CauchyField.identification CauchyField.mul =
RealRing.mul
```

### CauchyField.transport_neg

[Line 53](../../../Mathematics/Analysis/CauchyField.v#L53) · definition

```text
transport (λ T : Type ↦ T → T) CauchyField.identification CauchyField.neg =
CutAddition.neg
```

### CauchyField.transport_zero

[Line 55](../../../Mathematics/Analysis/CauchyField.v#L55) · definition

```text
transport (id Type) CauchyField.identification CauchyField.zero = CutAddition.zero
```

### CauchyField.transport_one

[Line 57](../../../Mathematics/Analysis/CauchyField.v#L57) · definition

```text
transport (id Type) CauchyField.identification CauchyField.one = CutAddition.one
```

### CauchyField.transport_rational

[Line 59](../../../Mathematics/Analysis/CauchyField.v#L59) · definition

```text
∏ q : RationalScale.Q,
transport (id Type) CauchyField.identification (Cauchy.rational q) =
Dedekind.rational q
```

### CauchyField.transport_le

[Line 62](../../../Mathematics/Analysis/CauchyField.v#L62) · definition

```text
transport (λ T : Type ↦ T → T → HProp) CauchyField.identification Cauchy.le =
Dedekind.le
```

### CauchyField.transport_lt

[Line 65](../../../Mathematics/Analysis/CauchyField.v#L65) · definition

```text
transport (λ T : Type ↦ T → T → HProp) CauchyField.identification Cauchy.lt =
Dedekind.lt
```

## Notation in context

[Line 12](../../../Mathematics/Analysis/CauchyField.v#L12) · `Local Notation R := RealRing.ring.`

[Line 13](../../../Mathematics/Analysis/CauchyField.v#L13) · `Local Notation C := Cauchy.Real.Real.`

[Line 14](../../../Mathematics/Analysis/CauchyField.v#L14) · `Local Notation D := Dedekind.Real.Real.`
