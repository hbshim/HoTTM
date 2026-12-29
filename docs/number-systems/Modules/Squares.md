# Squares

[A square root of minus one](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v)

```text
Require Import HoTTM.Mathematics.Algebra.Squares.
```

## Definitions and results

### Squares.nonnegative

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L12) · definition

```text
∏ {R : CommutativeRing}, PositiveCone R → R → Type
```

### Squares.square_zero

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L13) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x : R,
  (PositiveCone.positive P (CommutativeRing.mul R x x) → 0)
  → x = CommutativeRing.zero R
```

### Squares.square

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L21) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P → ∏ x : R, Squares.nonnegative P (CommutativeRing.mul R x x)
```

### Squares.sum

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L31) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x y : R,
  Squares.nonnegative P x
  → Squares.nonnegative P y → Squares.nonnegative P (CommutativeRing.add R x y)
```

### Squares.vanishing

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L37) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x y : R,
  Squares.nonnegative P x
  → Squares.nonnegative P y
    → CommutativeRing.add R x y = CommutativeRing.zero R
      → x = CommutativeRing.zero R
```

### Squares.component

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L47) · definition

```text
∏ {R : CommutativeRing} (P : PositiveCone R),
LinearOrderStructure P
→ ∏ x y : R,
  CommutativeRing.add R (CommutativeRing.mul R x x) (CommutativeRing.mul R y y) =
  CommutativeRing.zero R → x = CommutativeRing.zero R
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L7) · `Local Notation pos := (PositiveCone.positive P).`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L8) · `Local Notation zero := (CommutativeRing.zero R).`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L9) · `Local Notation opp := (CommutativeRing.neg R).`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L10) · `Local Notation plus := (CommutativeRing.add R).`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Squares.v#L11) · `Local Notation times := (CommutativeRing.mul R).`
