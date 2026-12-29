# Polynomials

[Computing with integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Polynomials.
```

## Definitions and results

### Polynomial.cons

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L26) · definition

```text
ℤ → ℤ[X] → ℤ[X]
```

### Polynomial.constant

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L35) · definition

```text
ℤ → ℤ[X]
```

### Polynomial.one

[Line 38](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L38) · definition

```text
ℤ[X]
```

### Polynomial.X

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L39) · definition

```text
ℤ[X]
```

### Polynomial.head

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L41) · definition

```text
ℤ[X] → ℤ
```

### Polynomial.tail

[Line 49](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L49) · definition

```text
ℤ[X] → ℤ[X]
```

### Polynomial.coeff

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L57) · definition

```text
ℤ[X] → ℕ → ℤ
```

### Polynomial.rect

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L62) · definition

```text
∏ P : ℤ[X] → Type,
P 0%poly → (∏ (a : ℤ) (p : ℤ[X]), P p → P (Polynomial.cons a p)) → ∏ p : ℤ[X], P p
```

### Polynomial.fold

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L72) · definition

```text
∏ {A : Type}, A → (ℤ → A → A) → ℤ[X] → A
```

### Polynomial.add

[Line 75](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L75) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.map

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L80) · definition

```text
(ℤ → ℤ) → ℤ[X] → ℤ[X]
```

### Polynomial.neg

[Line 83](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L83) · definition

```text
ℤ[X] → ℤ[X]
```

### Polynomial.sub

[Line 84](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L84) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.scale

[Line 85](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L85) · definition

```text
ℤ → ℤ[X] → ℤ[X]
```

### Polynomial.mul

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L88) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.pow

[Line 91](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L91) · definition

```text
ℤ[X] → ℕ → ℤ[X]
```

### Polynomial.eval

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L94) · definition

```text
ℤ[X] → ℤ → ℤ
```

### Polynomial.Numerals.read

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L99) · definition

```text
RocqNumberBridge.num_int → ℤ[X]
```

### Polynomial.Numerals.write

[Line 103](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L103) · definition

```text
ℤ[X] → option RocqNumberBridge.num_int
```

### Polynomial.read_leading

[Line 131](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L131) · definition

```text
RocqNumberBridge.num_int → option Integer.Nonzero
```

### Polynomial.write_leading

[Line 136](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L136) · definition

```text
Integer.Nonzero → RocqNumberBridge.num_int
```

### Polynomial.head_cons

[Line 145](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L145) · definition

```text
∏ (a : ℤ) (p : ℤ[X]), Polynomial.head (Polynomial.cons a p) = a
```

### Polynomial.tail_cons

[Line 152](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L152) · definition

```text
∏ (a : ℤ) (p : ℤ[X]), Polynomial.tail (Polynomial.cons a p) = p
```

### Polynomial.cons_head_tail

[Line 159](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L159) · definition

```text
∏ p : ℤ[X], Polynomial.cons (Polynomial.head p) (Polynomial.tail p) = p
```

### Polynomial.coeff_zero

[Line 167](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L167) · definition

```text
∏ n : ℕ, coeff 0 n = 0%Z
```

### Polynomial.coeff_cons_succ

[Line 170](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L170) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (n : ℕ), coeff (Polynomial.cons a p) (Nat.succ n) = coeff p n
```

### Polynomial.eq_zero

[Line 174](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L174) · definition

```text
∏ p : ℤ[X], (∏ n : ℕ, coeff p n = 0%Z) → p = 0%poly
```

### Polynomial.ext

[Line 184](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L184) · definition

```text
∏ p q : ℤ[X], (∏ n : ℕ, coeff p n = coeff q n) → p = q
```

### Polynomial.eq_iff_coeff

[Line 196](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L196) · definition

```text
∏ p q : ℤ[X], p = q ↔ (∏ n : ℕ, coeff p n = coeff q n)
```

### Polynomial.constant_injective

[Line 200](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L200) · definition

```text
∏ a b : ℤ, a = b → a = b
```

### Polynomial.fold_cons

[Line 205](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L205) · definition

```text
∏ {A : Type} (base : A) (step : ℤ → A → A),
step 0%Z base = base
→ ∏ (a : ℤ) (p : ℤ[X]),
  Polynomial.fold base step (Polynomial.cons a p) =
  step a (Polynomial.fold base step p)
```

### Polynomial.eval_cons

[Line 217](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L217) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (x : ℤ), eval (Polynomial.cons a p) x = (a + x * eval p x)%Z
```

### Polynomial.eval_constant

[Line 221](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L221) · definition

```text
∏ a x : ℤ, eval a x = a
```

### Polynomial.add_cons

[Line 227](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L227) · definition

```text
∏ (a : ℤ) (p q : ℤ[X]),
(Polynomial.cons a p + q)%poly =
Polynomial.cons (a + Polynomial.head q) (p + Polynomial.tail q)
```

### Polynomial.coeff_add

[Line 237](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L237) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ), coeff (p + q) n = (coeff p n + coeff q n)%Z
```

### Polynomial.add_zero

[Line 250](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L250) · definition

```text
∏ p : ℤ[X], (p + 0)%poly = p
```

### Polynomial.map_cons

[Line 256](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L256) · definition

```text
∏ f : ℤ → ℤ,
f 0%Z = 0%Z
→ ∏ (a : ℤ) (p : ℤ[X]),
  Polynomial.map f (Polynomial.cons a p) =
  Polynomial.cons (f a) (Polynomial.map f p)
```

### Polynomial.coeff_map

[Line 260](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L260) · definition

```text
∏ f : ℤ → ℤ,
f 0%Z = 0%Z → ∏ (p : ℤ[X]) (n : ℕ), coeff (Polynomial.map f p) n = f (coeff p n)
```

### Polynomial.coeff_neg

[Line 271](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L271) · definition

```text
∏ (p : ℤ[X]) (n : ℕ), coeff (- p) n = (- coeff p n)%Z
```

### Polynomial.coeff_sub

[Line 275](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L275) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ), coeff (p - q) n = (coeff p n - coeff q n)%Z
```

### Polynomial.sub_self

[Line 279](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L279) · definition

```text
∏ p : ℤ[X], (p - p)%poly = 0%poly
```

### Polynomial.coeff_scale

[Line 285](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L285) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (n : ℕ), coeff (Polynomial.scale a p) n = (a * coeff p n)%Z
```

### Polynomial.scale_zero_left

[Line 289](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L289) · definition

```text
∏ q : ℤ[X], Polynomial.scale 0 q = 0%poly
```

### Polynomial.mul_cons

[Line 292](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L292) · definition

```text
∏ (a : ℤ) (p q : ℤ[X]),
(Polynomial.cons a p * q)%poly =
(Polynomial.scale a q + Polynomial.cons 0 (p * q))%poly
```

### Polynomial.mul_head_tail

[Line 300](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L300) · definition

```text
∏ p q : ℤ[X],
(p * q)%poly =
(Polynomial.scale (Polynomial.head p) q + Polynomial.cons 0 (Polynomial.tail p * q))%poly
```

### Polynomial.coeff_mul_zero

[Line 305](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L305) · definition

```text
∏ p q : ℤ[X], coeff (p * q) 0 = (coeff p 0 * coeff q 0)%Z
```

### Polynomial.coeff_mul_succ

[Line 315](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L315) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ),
coeff (p * q) (Nat.succ n) =
(coeff p 0 * coeff q (Nat.succ n) + coeff (Polynomial.tail p * q) n)%Z
```

### Polynomial.constant_add

[Line 325](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L325) · definition

```text
∏ a b : ℤ, (a + b)%Z = (a + b)%poly
```

### Polynomial.constant_neg

[Line 332](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L332) · definition

```text
∏ a : ℤ, (- a)%Z = (- a)%poly
```

### Polynomial.constant_sub

[Line 335](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L335) · definition

```text
∏ a b : ℤ, (a - b)%Z = (a - b)%poly
```

### Polynomial.constant_mul

[Line 338](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L338) · definition

```text
∏ a b : ℤ, (a * b)%Z = (a * b)%poly
```

### Polynomial.constant_pow

[Line 347](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L347) · definition

```text
∏ (a : ℤ) (n : ℕ), (a ^ n)%Z = (a ^ n)%poly
```

## Inductives and rules

### Polynomial.Terms

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · inductive

```text
Type
```

### Polynomial.last

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · constructor

```text
Integer.Nonzero → Polynomial.Terms
```

### Polynomial.lower

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · constructor

```text
ℤ → Polynomial.Terms → Polynomial.Terms
```

### Polynomial.Terms_rect

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Type,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_ind

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Prop,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_rec

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Set,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_sind

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → SProp,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Polynomial

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · inductive

```text
Type
```

### Polynomial.zero

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · constructor

```text
ℤ[X]
```

### Polynomial.terms

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · constructor

```text
Polynomial.Terms → ℤ[X]
```

### Polynomial.Polynomial_rect

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Type,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_ind

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Prop,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_rec

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Set,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_sind

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → SProp,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

## Notation in context

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L21) · `Notation "'ℤ' [ 'X' ]" := Polynomial (format "ℤ [ X ]") : type_scope.`

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L115) · `Infix "+" := add : polynomial_scope.`

[Line 116](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L116) · `Infix "-" := sub : polynomial_scope.`

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L117) · `Notation "- p" := (neg p) : polynomial_scope.`

[Line 118](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L118) · `Infix "*" := mul : polynomial_scope.`

[Line 119](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L119) · `Notation "p ^ n" := (pow p n%_nat) : polynomial_scope.`

[Line 120](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L120) · `Notation "'⟦' a ; .. ; b '⟧'" := (cons a%_Z .. (cons b%_Z zero) ..) : polynomial_scope.`

[Line 138](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v#L138) · `Notation "'⟦' a ; .. ; b ; c '⟧'" := (terms (lower a%_Z .. (lower b%_Z (last c%_lead)) ..)) (only printing) : polynomial_scope.`
