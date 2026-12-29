# Locators

[What a locator tells a program](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v)

```text
Require Import HoTTM.Mathematics.Analysis.Locators.
```

## Definitions and results

### Locator

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L16) · definition

```text
Dedekind.Real.Real → Type
```

### Locators.from_lower

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L22) · definition

```text
∏ (x : Dedekind.Real.Real) (q : Q),
Dedekind.Real.lower x q → Dedekind.lt (Dedekind.rational q) x
```

### Locators.to_lower

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L29) · definition

```text
∏ (x : Dedekind.Real.Real) (q : Q),
Dedekind.lt (Dedekind.rational q) x → Dedekind.Real.lower x q
```

### Locators.from_upper

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L35) · definition

```text
∏ (x : Dedekind.Real.Real) (r : Q),
Dedekind.upper x r → Dedekind.lt x (Dedekind.rational r)
```

### Locators.to_upper

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L40) · definition

```text
∏ (x : Dedekind.Real.Real) (r : Q),
Dedekind.lt x (Dedekind.rational r) → Dedekind.upper x r
```

### Locators.rational_locator

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L46) · definition

```text
∏ a : Q, Locator (Dedekind.rational a)
```

### Locators.classical

[Line 53](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L53) · definition

```text
∏ x : Dedekind.Real.Real, Locator x
```

### Locators.answer

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Locators.v#L60) · definition

```text
∏ {A B : Type}, A + B → ℕ
```
