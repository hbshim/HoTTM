# Division

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Division.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Division.
```

## Definitions and results

### Division.step

[Line 16](../../../Mathematics/Arithmetic/Division.v#L16) · definition

```text
ℕ → Division.Counter.Counter → Division.Counter.Counter
```

### Division.count

[Line 23](../../../Mathematics/Arithmetic/Division.v#L23) · definition

```text
ℕ → ℕ → Division.Counter.Counter
```

### Division.natural

[Line 28](../../../Mathematics/Arithmetic/Division.v#L28) · definition

```text
ℕ → ℕ → ℤ × ℕ
```

### Division.by_positive

[Line 33](../../../Mathematics/Arithmetic/Division.v#L33) · definition

```text
ℤ → ℕ → ℤ × ℕ
```

### Division.signed_nonzero

[Line 42](../../../Mathematics/Arithmetic/Division.v#L42) · definition

```text
∏ b : Integer.Nonzero, Integer.signed b = 0 → 0
```

### Division.divmod

[Line 45](../../../Mathematics/Arithmetic/Division.v#L45) · definition

```text
ℤ → ∏ b : ℤ, (b = 0 → 0) → ℤ × ℕ
```

## Structures and generated fields

### Division.Counter.Counter

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · inductive

```text
Type
```

### Division.Counter.Build_Counter

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · constructor

```text
ℕ → ℕ → ℕ → Division.Counter.Counter
```

### Division.Counter.Counter_rect

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
∏ P : Division.Counter.Counter → Type,
(∏ quotient remainder complement : ℕ,
 P
   {|
     Division.Counter.quotient := quotient;
     Division.Counter.remainder := remainder;
     Division.Counter.complement := complement
   |})
→ ∏ c : Division.Counter.Counter, P c
```

### Division.Counter.Counter_ind

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
∏ P : Division.Counter.Counter → Prop,
(∏ quotient remainder complement : ℕ,
 P
   {|
     Division.Counter.quotient := quotient;
     Division.Counter.remainder := remainder;
     Division.Counter.complement := complement
   |})
→ ∏ c : Division.Counter.Counter, P c
```

### Division.Counter.Counter_rec

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
∏ P : Division.Counter.Counter → Set,
(∏ quotient remainder complement : ℕ,
 P
   {|
     Division.Counter.quotient := quotient;
     Division.Counter.remainder := remainder;
     Division.Counter.complement := complement
   |})
→ ∏ c : Division.Counter.Counter, P c
```

### Division.Counter.Counter_sind

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
∏ P : Division.Counter.Counter → SProp,
(∏ quotient remainder complement : ℕ,
 P
   {|
     Division.Counter.quotient := quotient;
     Division.Counter.remainder := remainder;
     Division.Counter.complement := complement
   |})
→ ∏ c : Division.Counter.Counter, P c
```

### Division.Counter.quotient

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
Division.Counter.Counter → ℕ
```

### Division.Counter.remainder

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
Division.Counter.Counter → ℕ
```

### Division.Counter.complement

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
Division.Counter.Counter → ℕ
```

### Division.Counter.quotient_pred

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
ℕ → Type
```

### Division.Counter.remainder_pred

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
ℕ → Type
```

### Division.Counter.pred

[Line 11](../../../Mathematics/Arithmetic/Division.v#L11) · definition

```text
ℕ → Type
```
