# RegularCompletion

[A Cauchy name and the real it represents](../Cauchy.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/RegularCompletion.v)

```text
Require Import HoTTM.Mathematics.Analysis.RegularCompletion.
```

## Definitions and results

### RegularCompletion.represents

[Line 13](../../../Mathematics/Analysis/RegularCompletion.v#L13) · definition

```text
Cauchy.Approximation.Approximation → Cauchy.Real.Real → Type
```

### RegularCompletion.encloses

[Line 15](../../../Mathematics/Analysis/RegularCompletion.v#L15) · definition

```text
∏ a : Cauchy.Approximation.Approximation,
RegularCompletion.represents a (Cauchy.limit a)
```

### RegularCompletion.names

[Line 16](../../../Mathematics/Analysis/RegularCompletion.v#L16) · definition

```text
∏ x : Cauchy.Real.Real,
exists_merely (λ a : Cauchy.Approximation.Approximation ↦ Cauchy.limit a = x)
```

### RegularCompletion.dense

[Line 21](../../../Mathematics/Analysis/RegularCompletion.v#L21) · definition

```text
∏ (x : Cauchy.Real.Real) (e : E),
exists_merely
  (λ q : Q
   ↦ Cauchy.le (Cauchy.rational q) x × Cauchy.le x (Cauchy.rational (shift q e)))
```

### RegularCompletion.rounded

[Line 29](../../../Mathematics/Analysis/RegularCompletion.v#L29) · definition

```text
∏ (x : Cauchy.Real.Real) (p : Q),
Cauchy.Real.lower x p
→ exists_merely (λ q : Scale.ring line ↦ (p < q) × Cauchy.Real.lower x q)
```

### RegularCompletion.unique

[Line 36](../../../Mathematics/Analysis/RegularCompletion.v#L36) · definition

```text
∏ (a : Cauchy.Approximation.Approximation) (x : Cauchy.Real.Real),
RegularCompletion.represents a x → Cauchy.limit a = x
```

## Notation in context

[Line 8](../../../Mathematics/Analysis/RegularCompletion.v#L8) · `Local Notation A := Approximation.`

[Line 9](../../../Mathematics/Analysis/RegularCompletion.v#L9) · `Local Notation C := Real.`

[Line 10](../../../Mathematics/Analysis/RegularCompletion.v#L10) · `Local Notation lo := Approximation.lower.`

[Line 11](../../../Mathematics/Analysis/RegularCompletion.v#L11) · `Local Notation hi := Approximation.upper.`

[Line 12](../../../Mathematics/Analysis/RegularCompletion.v#L12) · `Local Notation L := Real.lower.`
