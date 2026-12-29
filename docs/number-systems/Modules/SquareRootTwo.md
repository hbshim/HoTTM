# SquareRootTwo

[What a locator tells a program](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Locators.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v)

```text
Require Import HoTTM.Mathematics.Analysis.SquareRootTwo.
```

## Definitions and results

### SquareRootTwo.two

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L11) · definition

```text
RationalScale.Q
```

### SquareRootTwo.certified

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L21) · definition

```text
∏ a : ℕ → Fraction,
(∏ n : ℕ, SqrtTwo.straddles (a n))
→ ∏ m : RationalScale.E → ℕ,
  (∏ i j : ℕ, RationalScale.le (SqrtTwo.lower_at (a i)) (SqrtTwo.upper_at (a j)))
  → (∏ e : RationalScale.E,
     RationalScale.lt (SqrtTwo.upper_at (a (m e)))
       (RationalScale.shift (SqrtTwo.lower_at (a (m e))) e))
    → SquareRootTwo.Enclosures.Enclosures
```

### SquareRootTwo.bisection

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L27) · definition

```text
SquareRootTwo.Enclosures.Enclosures
```

### SquareRootTwo.lower

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L29) · definition

```text
ℕ → RationalScale.Q
```

### SquareRootTwo.upper

[Line 30](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L30) · definition

```text
ℕ → RationalScale.Q
```

### SquareRootTwo.index

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L31) · definition

```text
RationalScale.E → ℕ
```

### SquareRootTwo.coherent

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L32) · definition

```text
∏ i j : ℕ,
RationalScale.le (SquareRootTwo.Enclosures.left SquareRootTwo.bisection i)
  (SquareRootTwo.Enclosures.right SquareRootTwo.bisection j)
```

### SquareRootTwo.thin

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L33) · definition

```text
∏ e : RationalScale.E,
RationalScale.lt
  (SquareRootTwo.Enclosures.right SquareRootTwo.bisection
     (SquareRootTwo.Enclosures.modulus SquareRootTwo.bisection e))
  (RationalScale.shift
     (SquareRootTwo.Enclosures.left SquareRootTwo.bisection
        (SquareRootTwo.Enclosures.modulus SquareRootTwo.bisection e))
     e)
```

### SquareRootTwo.approximation

[Line 36](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L36) · definition

```text
Cauchy.Approximation.Approximation
```

### SquareRootTwo.cauchy

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L39) · definition

```text
Cauchy.Real.Real
```

### SquareRootTwo.cut

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L40) · definition

```text
Subset RationalScale.Q
```

### SquareRootTwo.agreement

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L41) · definition

```text
Cauchy.bounds SquareRootTwo.approximation = SquareRootTwo.cut
```

### SquareRootTwo.dedekind

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L52) · definition

```text
Dedekind.Real.Real
```

### SquareRootTwo.comparison

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L64) · definition

```text
RealComparison.compare SquareRootTwo.cauchy = SquareRootTwo.dedekind
```

### SquareRootTwo.locator

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L73) · definition

```text
Locator SquareRootTwo.dedekind
```

## Structures and generated fields

### SquareRootTwo.Enclosures.Enclosures

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · inductive

```text
Type
```

### SquareRootTwo.Enclosures.Build_Enclosures

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · constructor

```text
∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ),
(∏ i j : ℕ, RationalScale.le (left i) (right j))
→ (∏ e : RationalScale.E,
   RationalScale.lt (right (modulus e)) (RationalScale.shift (left (modulus e)) e))
  → (∏ n : ℕ,
     RationalScale.le (CommutativeRing.mul RationalScale.ring (left n) (left n))
       SquareRootTwo.two
     × RationalScale.le SquareRootTwo.two
         (CommutativeRing.mul RationalScale.ring (right n) (right n)))
    → SquareRootTwo.Enclosures.Enclosures
```

### SquareRootTwo.Enclosures.Enclosures_rect

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ P : SquareRootTwo.Enclosures.Enclosures → Type,
(∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ)
 (consistent : ∏ i j : ℕ, RationalScale.le (left i) (right j))
 (error : ∏ e : RationalScale.E,
          RationalScale.lt (right (modulus e))
            (RationalScale.shift (left (modulus e)) e))
 (squares : ∏ n : ℕ,
            RationalScale.le
              (CommutativeRing.mul RationalScale.ring (left n) (left n))
              SquareRootTwo.two
            × RationalScale.le SquareRootTwo.two
                (CommutativeRing.mul RationalScale.ring (right n) (right n))),
 P
   {|
     SquareRootTwo.Enclosures.left := left;
     SquareRootTwo.Enclosures.right := right;
     SquareRootTwo.Enclosures.modulus := modulus;
     SquareRootTwo.Enclosures.consistent := consistent;
     SquareRootTwo.Enclosures.error := error;
     SquareRootTwo.Enclosures.squares := squares
   |})
→ ∏ e : SquareRootTwo.Enclosures.Enclosures, P e
```

### SquareRootTwo.Enclosures.Enclosures_ind

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ P : SquareRootTwo.Enclosures.Enclosures → Prop,
(∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ)
 (consistent : ∏ i j : ℕ, RationalScale.le (left i) (right j))
 (error : ∏ e : RationalScale.E,
          RationalScale.lt (right (modulus e))
            (RationalScale.shift (left (modulus e)) e))
 (squares : ∏ n : ℕ,
            RationalScale.le
              (CommutativeRing.mul RationalScale.ring (left n) (left n))
              SquareRootTwo.two
            × RationalScale.le SquareRootTwo.two
                (CommutativeRing.mul RationalScale.ring (right n) (right n))),
 P
   {|
     SquareRootTwo.Enclosures.left := left;
     SquareRootTwo.Enclosures.right := right;
     SquareRootTwo.Enclosures.modulus := modulus;
     SquareRootTwo.Enclosures.consistent := consistent;
     SquareRootTwo.Enclosures.error := error;
     SquareRootTwo.Enclosures.squares := squares
   |})
→ ∏ e : SquareRootTwo.Enclosures.Enclosures, P e
```

### SquareRootTwo.Enclosures.Enclosures_rec

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ P : SquareRootTwo.Enclosures.Enclosures → Set,
(∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ)
 (consistent : ∏ i j : ℕ, RationalScale.le (left i) (right j))
 (error : ∏ e : RationalScale.E,
          RationalScale.lt (right (modulus e))
            (RationalScale.shift (left (modulus e)) e))
 (squares : ∏ n : ℕ,
            RationalScale.le
              (CommutativeRing.mul RationalScale.ring (left n) (left n))
              SquareRootTwo.two
            × RationalScale.le SquareRootTwo.two
                (CommutativeRing.mul RationalScale.ring (right n) (right n))),
 P
   {|
     SquareRootTwo.Enclosures.left := left;
     SquareRootTwo.Enclosures.right := right;
     SquareRootTwo.Enclosures.modulus := modulus;
     SquareRootTwo.Enclosures.consistent := consistent;
     SquareRootTwo.Enclosures.error := error;
     SquareRootTwo.Enclosures.squares := squares
   |})
→ ∏ e : SquareRootTwo.Enclosures.Enclosures, P e
```

### SquareRootTwo.Enclosures.Enclosures_sind

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ P : SquareRootTwo.Enclosures.Enclosures → SProp,
(∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ)
 (consistent : ∏ i j : ℕ, RationalScale.le (left i) (right j))
 (error : ∏ e : RationalScale.E,
          RationalScale.lt (right (modulus e))
            (RationalScale.shift (left (modulus e)) e))
 (squares : ∏ n : ℕ,
            RationalScale.le
              (CommutativeRing.mul RationalScale.ring (left n) (left n))
              SquareRootTwo.two
            × RationalScale.le SquareRootTwo.two
                (CommutativeRing.mul RationalScale.ring (right n) (right n))),
 P
   {|
     SquareRootTwo.Enclosures.left := left;
     SquareRootTwo.Enclosures.right := right;
     SquareRootTwo.Enclosures.modulus := modulus;
     SquareRootTwo.Enclosures.consistent := consistent;
     SquareRootTwo.Enclosures.error := error;
     SquareRootTwo.Enclosures.squares := squares
   |})
→ ∏ e : SquareRootTwo.Enclosures.Enclosures, P e
```

### SquareRootTwo.Enclosures.left

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
SquareRootTwo.Enclosures.Enclosures → ℕ → RationalScale.Q
```

### SquareRootTwo.Enclosures.right

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
SquareRootTwo.Enclosures.Enclosures → ℕ → RationalScale.Q
```

### SquareRootTwo.Enclosures.modulus

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
SquareRootTwo.Enclosures.Enclosures → RationalScale.E → ℕ
```

### SquareRootTwo.Enclosures.consistent

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ (e0 : SquareRootTwo.Enclosures.Enclosures) (i j : ℕ),
RationalScale.le (SquareRootTwo.Enclosures.left e0 i)
  (SquareRootTwo.Enclosures.right e0 j)
```

### SquareRootTwo.Enclosures.error

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ (e0 : SquareRootTwo.Enclosures.Enclosures) (e : RationalScale.E),
RationalScale.lt
  (SquareRootTwo.Enclosures.right e0 (SquareRootTwo.Enclosures.modulus e0 e))
  (RationalScale.shift
     (SquareRootTwo.Enclosures.left e0 (SquareRootTwo.Enclosures.modulus e0 e)) e)
```

### SquareRootTwo.Enclosures.squares

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ (e0 : SquareRootTwo.Enclosures.Enclosures) (n : ℕ),
RationalScale.le
  (CommutativeRing.mul RationalScale.ring (SquareRootTwo.Enclosures.left e0 n)
     (SquareRootTwo.Enclosures.left e0 n))
  SquareRootTwo.two
× RationalScale.le SquareRootTwo.two
    (CommutativeRing.mul RationalScale.ring (SquareRootTwo.Enclosures.right e0 n)
       (SquareRootTwo.Enclosures.right e0 n))
```

### SquareRootTwo.Enclosures.left_pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
(ℕ → RationalScale.Q) → Type
```

### SquareRootTwo.Enclosures.right_pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
(ℕ → RationalScale.Q) → Type
```

### SquareRootTwo.Enclosures.modulus_pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
(RationalScale.E → ℕ) → Type
```

### SquareRootTwo.Enclosures.consistent_pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ left right : ℕ → RationalScale.Q,
(∏ i j : ℕ, RationalScale.le (left i) (right j)) → Type
```

### SquareRootTwo.Enclosures.error_pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ (left right : ℕ → RationalScale.Q) (modulus : RationalScale.E → ℕ),
(∏ e : RationalScale.E,
 RationalScale.lt (right (modulus e)) (RationalScale.shift (left (modulus e)) e))
→ Type
```

### SquareRootTwo.Enclosures.pred

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L13) · definition

```text
∏ left right : ℕ → RationalScale.Q,
(∏ n : ℕ,
 RationalScale.le (CommutativeRing.mul RationalScale.ring (left n) (left n))
   SquareRootTwo.two
 × RationalScale.le SquareRootTwo.two
     (CommutativeRing.mul RationalScale.ring (right n) (right n)))
→ Type
```

## Notation in context

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/SquareRootTwo.v#L12) · `Local Notation M := (CommutativeRing.mul RationalScale.ring).`
