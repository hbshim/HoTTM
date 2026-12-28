# BisectionValue

[Taking a nonnegative square root](../Roots.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/BisectionValue.v)

```text
Require Import HoTTM.Mathematics.Analysis.BisectionValue.
```

## Definitions and results

### BisectionValue.bounds

[Line 17](../../../Mathematics/Analysis/BisectionValue.v#L17) · definition

```text
∏ n : ℕ,
(SquareRootTwo.Enclosures.left SquareRootTwo.bisection n *
 SquareRootTwo.Enclosures.left SquareRootTwo.bisection n ≤ SquareRootTwo.two)
× (SquareRootTwo.two
   ≤ SquareRootTwo.Enclosures.right SquareRootTwo.bisection n *
     SquareRootTwo.Enclosures.right SquareRootTwo.bisection n)
```

### BisectionValue.initial

[Line 18](../../../Mathematics/Analysis/BisectionValue.v#L18) · definition

```text
SquareRootTwo.lower 0 = I
```

### BisectionValue.positive

[Line 19](../../../Mathematics/Analysis/BisectionValue.v#L19) · definition

```text
O < SquareRootTwo.lower 0
```

### BisectionValue.two_positive

[Line 21](../../../Mathematics/Analysis/BisectionValue.v#L21) · definition

```text
O < SquareRootTwo.two
```

### BisectionValue.identifies

[Line 24](../../../Mathematics/Analysis/BisectionValue.v#L24) · theorem

```text
SquareRootTwo.dedekind = RealRoot.sqrt (incl SquareRootTwo.two)
```

### BisectionValue.positive_root

[Line 41](../../../Mathematics/Analysis/BisectionValue.v#L41) · definition

```text
PositiveProduct.positive SquareRootTwo.dedekind
```

### BisectionValue.square

[Line 43](../../../Mathematics/Analysis/BisectionValue.v#L43) · definition

```text
RealRing.mul SquareRootTwo.dedekind SquareRootTwo.dedekind = incl SquareRootTwo.two
```

## Notation in context

[Line 6](../../../Mathematics/Analysis/BisectionValue.v#L6) · `Local Notation R := RationalScale.ring.`

[Line 7](../../../Mathematics/Analysis/BisectionValue.v#L7) · `Local Notation D := Dedekind.Real.Real.`

[Line 8](../../../Mathematics/Analysis/BisectionValue.v#L8) · `Local Notation L := Dedekind.Real.lower.`

[Line 9](../../../Mathematics/Analysis/BisectionValue.v#L9) · `Local Notation U := Dedekind.upper.`

[Line 10](../../../Mathematics/Analysis/BisectionValue.v#L10) · `Local Notation O := Ground.zero.`

[Line 11](../../../Mathematics/Analysis/BisectionValue.v#L11) · `Local Notation I := Ground.one.`

[Line 12](../../../Mathematics/Analysis/BisectionValue.v#L12) · `Local Notation down := Dedekind.Real.down.`

[Line 13](../../../Mathematics/Analysis/BisectionValue.v#L13) · `Local Notation round := Dedekind.Real.round.`

[Line 14](../../../Mathematics/Analysis/BisectionValue.v#L14) · `Local Notation incl := Dedekind.rational.`
