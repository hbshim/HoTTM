# Locators

[What a locator tells a program](../Locators.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/Locators.v)

```text
Require Import HoTTM.Mathematics.Analysis.Locators.
```

## Definitions and results

### Locator

[Line 15](../../../Mathematics/Analysis/Locators.v#L15) · definition

```text
Dedekind.Real.Real → Type
```

### Locators.from_lower

[Line 21](../../../Mathematics/Analysis/Locators.v#L21) · definition

```text
∏ (x : Dedekind.Real.Real) (q : Q),
Dedekind.Real.lower x q → Dedekind.lt (Dedekind.rational q) x
```

### Locators.to_lower

[Line 28](../../../Mathematics/Analysis/Locators.v#L28) · definition

```text
∏ (x : Dedekind.Real.Real) (q : Q),
Dedekind.lt (Dedekind.rational q) x → Dedekind.Real.lower x q
```

### Locators.from_upper

[Line 34](../../../Mathematics/Analysis/Locators.v#L34) · definition

```text
∏ (x : Dedekind.Real.Real) (r : Q),
Dedekind.upper x r → Dedekind.lt x (Dedekind.rational r)
```

### Locators.to_upper

[Line 39](../../../Mathematics/Analysis/Locators.v#L39) · definition

```text
∏ (x : Dedekind.Real.Real) (r : Q),
Dedekind.lt x (Dedekind.rational r) → Dedekind.upper x r
```

### Locators.rational_locator

[Line 45](../../../Mathematics/Analysis/Locators.v#L45) · definition

```text
∏ a : Q, Locator (Dedekind.rational a)
```

### Locators.classical

[Line 51](../../../Mathematics/Analysis/Locators.v#L51) · definition

```text
∏ x : Dedekind.Real.Real, Locator x
```

### Locators.answer

[Line 58](../../../Mathematics/Analysis/Locators.v#L58) · definition

```text
∏ {A B : Type}, A + B → ℕ
```
