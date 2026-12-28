# Polynomials

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/Polynomials.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.Polynomials.
```

## Definitions and results

### Polynomial.cons

[Line 25](../../../Mathematics/Arithmetic/Polynomials.v#L25) · definition

```text
ℤ → ℤ[X] → ℤ[X]
```

### Polynomial.constant

[Line 34](../../../Mathematics/Arithmetic/Polynomials.v#L34) · definition

```text
ℤ → ℤ[X]
```

### Polynomial.one

[Line 37](../../../Mathematics/Arithmetic/Polynomials.v#L37) · definition

```text
ℤ[X]
```

### Polynomial.X

[Line 38](../../../Mathematics/Arithmetic/Polynomials.v#L38) · definition

```text
ℤ[X]
```

### Polynomial.head

[Line 40](../../../Mathematics/Arithmetic/Polynomials.v#L40) · definition

```text
ℤ[X] → ℤ
```

### Polynomial.tail

[Line 48](../../../Mathematics/Arithmetic/Polynomials.v#L48) · definition

```text
ℤ[X] → ℤ[X]
```

### Polynomial.coeff

[Line 56](../../../Mathematics/Arithmetic/Polynomials.v#L56) · definition

```text
ℤ[X] → ℕ → ℤ
```

### Polynomial.rect

[Line 61](../../../Mathematics/Arithmetic/Polynomials.v#L61) · definition

```text
∏ P : ℤ[X] → Type,
P 0%poly → (∏ (a : ℤ) (p : ℤ[X]), P p → P (Polynomial.cons a p)) → ∏ p : ℤ[X], P p
```

### Polynomial.fold

[Line 71](../../../Mathematics/Arithmetic/Polynomials.v#L71) · definition

```text
∏ {A : Type}, A → (ℤ → A → A) → ℤ[X] → A
```

### Polynomial.add

[Line 74](../../../Mathematics/Arithmetic/Polynomials.v#L74) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.map

[Line 79](../../../Mathematics/Arithmetic/Polynomials.v#L79) · definition

```text
(ℤ → ℤ) → ℤ[X] → ℤ[X]
```

### Polynomial.neg

[Line 82](../../../Mathematics/Arithmetic/Polynomials.v#L82) · definition

```text
ℤ[X] → ℤ[X]
```

### Polynomial.sub

[Line 83](../../../Mathematics/Arithmetic/Polynomials.v#L83) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.scale

[Line 84](../../../Mathematics/Arithmetic/Polynomials.v#L84) · definition

```text
ℤ → ℤ[X] → ℤ[X]
```

### Polynomial.mul

[Line 87](../../../Mathematics/Arithmetic/Polynomials.v#L87) · definition

```text
ℤ[X] → ℤ[X] → ℤ[X]
```

### Polynomial.pow

[Line 90](../../../Mathematics/Arithmetic/Polynomials.v#L90) · definition

```text
ℤ[X] → ℕ → ℤ[X]
```

### Polynomial.eval

[Line 93](../../../Mathematics/Arithmetic/Polynomials.v#L93) · definition

```text
ℤ[X] → ℤ → ℤ
```

### Polynomial.Numerals.read

[Line 98](../../../Mathematics/Arithmetic/Polynomials.v#L98) · definition

```text
RocqNumberBridge.num_int → ℤ[X]
```

### Polynomial.Numerals.write

[Line 102](../../../Mathematics/Arithmetic/Polynomials.v#L102) · definition

```text
ℤ[X] → option RocqNumberBridge.num_int
```

### Polynomial.read_leading

[Line 130](../../../Mathematics/Arithmetic/Polynomials.v#L130) · definition

```text
RocqNumberBridge.num_int → option Integer.Nonzero
```

### Polynomial.write_leading

[Line 135](../../../Mathematics/Arithmetic/Polynomials.v#L135) · definition

```text
Integer.Nonzero → RocqNumberBridge.num_int
```

### Polynomial.head_cons

[Line 144](../../../Mathematics/Arithmetic/Polynomials.v#L144) · definition

```text
∏ (a : ℤ) (p : ℤ[X]), Polynomial.head (Polynomial.cons a p) = a
```

### Polynomial.tail_cons

[Line 151](../../../Mathematics/Arithmetic/Polynomials.v#L151) · definition

```text
∏ (a : ℤ) (p : ℤ[X]), Polynomial.tail (Polynomial.cons a p) = p
```

### Polynomial.cons_head_tail

[Line 158](../../../Mathematics/Arithmetic/Polynomials.v#L158) · definition

```text
∏ p : ℤ[X], Polynomial.cons (Polynomial.head p) (Polynomial.tail p) = p
```

### Polynomial.coeff_zero

[Line 166](../../../Mathematics/Arithmetic/Polynomials.v#L166) · definition

```text
∏ n : ℕ, coeff 0 n = 0%Z
```

### Polynomial.coeff_cons_succ

[Line 169](../../../Mathematics/Arithmetic/Polynomials.v#L169) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (n : ℕ), coeff (Polynomial.cons a p) (Nat.succ n) = coeff p n
```

### Polynomial.eq_zero

[Line 173](../../../Mathematics/Arithmetic/Polynomials.v#L173) · definition

```text
∏ p : ℤ[X], (∏ n : ℕ, coeff p n = 0%Z) → p = 0%poly
```

### Polynomial.ext

[Line 183](../../../Mathematics/Arithmetic/Polynomials.v#L183) · definition

```text
∏ p q : ℤ[X], (∏ n : ℕ, coeff p n = coeff q n) → p = q
```

### Polynomial.eq_iff_coeff

[Line 194](../../../Mathematics/Arithmetic/Polynomials.v#L194) · definition

```text
∏ p q : ℤ[X], p = q ↔ (∏ n : ℕ, coeff p n = coeff q n)
```

### Polynomial.constant_injective

[Line 198](../../../Mathematics/Arithmetic/Polynomials.v#L198) · definition

```text
∏ a b : ℤ, a = b → a = b
```

### Polynomial.fold_cons

[Line 203](../../../Mathematics/Arithmetic/Polynomials.v#L203) · definition

```text
∏ {A : Type} (base : A) (step : ℤ → A → A),
step 0%Z base = base
→ ∏ (a : ℤ) (p : ℤ[X]),
  Polynomial.fold base step (Polynomial.cons a p) =
  step a (Polynomial.fold base step p)
```

### Polynomial.eval_cons

[Line 214](../../../Mathematics/Arithmetic/Polynomials.v#L214) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (x : ℤ), eval (Polynomial.cons a p) x = (a + x * eval p x)%Z
```

### Polynomial.eval_constant

[Line 218](../../../Mathematics/Arithmetic/Polynomials.v#L218) · definition

```text
∏ a x : ℤ, eval a x = a
```

### Polynomial.add_cons

[Line 224](../../../Mathematics/Arithmetic/Polynomials.v#L224) · definition

```text
∏ (a : ℤ) (p q : ℤ[X]),
(Polynomial.cons a p + q)%poly =
Polynomial.cons (a + Polynomial.head q) (p + Polynomial.tail q)
```

### Polynomial.coeff_add

[Line 234](../../../Mathematics/Arithmetic/Polynomials.v#L234) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ), coeff (p + q) n = (coeff p n + coeff q n)%Z
```

### Polynomial.add_zero

[Line 247](../../../Mathematics/Arithmetic/Polynomials.v#L247) · definition

```text
∏ p : ℤ[X], (p + 0)%poly = p
```

### Polynomial.map_cons

[Line 253](../../../Mathematics/Arithmetic/Polynomials.v#L253) · definition

```text
∏ f : ℤ → ℤ,
f 0%Z = 0%Z
→ ∏ (a : ℤ) (p : ℤ[X]),
  Polynomial.map f (Polynomial.cons a p) =
  Polynomial.cons (f a) (Polynomial.map f p)
```

### Polynomial.coeff_map

[Line 257](../../../Mathematics/Arithmetic/Polynomials.v#L257) · definition

```text
∏ f : ℤ → ℤ,
f 0%Z = 0%Z → ∏ (p : ℤ[X]) (n : ℕ), coeff (Polynomial.map f p) n = f (coeff p n)
```

### Polynomial.coeff_neg

[Line 268](../../../Mathematics/Arithmetic/Polynomials.v#L268) · definition

```text
∏ (p : ℤ[X]) (n : ℕ), coeff (- p) n = (- coeff p n)%Z
```

### Polynomial.coeff_sub

[Line 272](../../../Mathematics/Arithmetic/Polynomials.v#L272) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ), coeff (p - q) n = (coeff p n - coeff q n)%Z
```

### Polynomial.sub_self

[Line 276](../../../Mathematics/Arithmetic/Polynomials.v#L276) · definition

```text
∏ p : ℤ[X], (p - p)%poly = 0%poly
```

### Polynomial.coeff_scale

[Line 282](../../../Mathematics/Arithmetic/Polynomials.v#L282) · definition

```text
∏ (a : ℤ) (p : ℤ[X]) (n : ℕ), coeff (Polynomial.scale a p) n = (a * coeff p n)%Z
```

### Polynomial.scale_zero_left

[Line 286](../../../Mathematics/Arithmetic/Polynomials.v#L286) · definition

```text
∏ q : ℤ[X], Polynomial.scale 0 q = 0%poly
```

### Polynomial.mul_cons

[Line 289](../../../Mathematics/Arithmetic/Polynomials.v#L289) · definition

```text
∏ (a : ℤ) (p q : ℤ[X]),
(Polynomial.cons a p * q)%poly =
(Polynomial.scale a q + Polynomial.cons 0 (p * q))%poly
```

### Polynomial.mul_head_tail

[Line 296](../../../Mathematics/Arithmetic/Polynomials.v#L296) · definition

```text
∏ p q : ℤ[X],
(p * q)%poly =
(Polynomial.scale (Polynomial.head p) q + Polynomial.cons 0 (Polynomial.tail p * q))%poly
```

### Polynomial.coeff_mul_zero

[Line 301](../../../Mathematics/Arithmetic/Polynomials.v#L301) · definition

```text
∏ p q : ℤ[X], coeff (p * q) 0 = (coeff p 0 * coeff q 0)%Z
```

### Polynomial.coeff_mul_succ

[Line 310](../../../Mathematics/Arithmetic/Polynomials.v#L310) · definition

```text
∏ (p q : ℤ[X]) (n : ℕ),
coeff (p * q) (Nat.succ n) =
(coeff p 0 * coeff q (Nat.succ n) + coeff (Polynomial.tail p * q) n)%Z
```

### Polynomial.constant_add

[Line 320](../../../Mathematics/Arithmetic/Polynomials.v#L320) · definition

```text
∏ a b : ℤ, (a + b)%Z = (a + b)%poly
```

### Polynomial.constant_neg

[Line 327](../../../Mathematics/Arithmetic/Polynomials.v#L327) · definition

```text
∏ a : ℤ, (- a)%Z = (- a)%poly
```

### Polynomial.constant_sub

[Line 330](../../../Mathematics/Arithmetic/Polynomials.v#L330) · definition

```text
∏ a b : ℤ, (a - b)%Z = (a - b)%poly
```

### Polynomial.constant_mul

[Line 333](../../../Mathematics/Arithmetic/Polynomials.v#L333) · definition

```text
∏ a b : ℤ, (a * b)%Z = (a * b)%poly
```

### Polynomial.constant_pow

[Line 342](../../../Mathematics/Arithmetic/Polynomials.v#L342) · definition

```text
∏ (a : ℤ) (n : ℕ), (a ^ n)%Z = (a ^ n)%poly
```

## Inductives and rules

### Polynomial.Terms

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · inductive

```text
Type
```

### Polynomial.last

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · constructor

```text
Integer.Nonzero → Polynomial.Terms
```

### Polynomial.lower

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · constructor

```text
ℤ → Polynomial.Terms → Polynomial.Terms
```

### Polynomial.Terms_rect

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Type,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_ind

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Prop,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_rec

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → Set,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Terms_sind

[Line 13](../../../Mathematics/Arithmetic/Polynomials.v#L13) · definition

```text
∏ P : Polynomial.Terms → SProp,
(∏ n : Integer.Nonzero, P (Polynomial.last n))
→ (∏ (i : ℤ) (t : Polynomial.Terms), P t → P (Polynomial.lower i t))
  → ∏ t : Polynomial.Terms, P t
```

### Polynomial.Polynomial

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · inductive

```text
Type
```

### Polynomial.zero

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · constructor

```text
ℤ[X]
```

### Polynomial.terms

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · constructor

```text
Polynomial.Terms → ℤ[X]
```

### Polynomial.Polynomial_rect

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Type,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_ind

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Prop,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_rec

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → Set,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

### Polynomial.Polynomial_sind

[Line 17](../../../Mathematics/Arithmetic/Polynomials.v#L17) · definition

```text
∏ P : ℤ[X] → SProp,
P 0%poly → (∏ t : Polynomial.Terms, P (Polynomial.terms t)) → ∏ p : ℤ[X], P p
```

## Notation in context

[Line 21](../../../Mathematics/Arithmetic/Polynomials.v#L21) · `Notation "'ℤ' [ 'X' ]" := Polynomial (format "ℤ [ X ]") : type_scope.`

[Line 114](../../../Mathematics/Arithmetic/Polynomials.v#L114) · `Infix "+" := add : polynomial_scope.`

[Line 115](../../../Mathematics/Arithmetic/Polynomials.v#L115) · `Infix "-" := sub : polynomial_scope.`

[Line 116](../../../Mathematics/Arithmetic/Polynomials.v#L116) · `Notation "- p" := (neg p) : polynomial_scope.`

[Line 117](../../../Mathematics/Arithmetic/Polynomials.v#L117) · `Infix "*" := mul : polynomial_scope.`

[Line 118](../../../Mathematics/Arithmetic/Polynomials.v#L118) · `Notation "p ^ n" := (pow p n%_nat) : polynomial_scope.`

[Line 119](../../../Mathematics/Arithmetic/Polynomials.v#L119) · `Notation "'⟦' a ; .. ; b '⟧'" := (cons a%_Z .. (cons b%_Z zero) ..) : polynomial_scope.`

[Line 137](../../../Mathematics/Arithmetic/Polynomials.v#L137) · `Notation "'⟦' a ; .. ; b ; c '⟧'" := (terms (lower a%_Z .. (lower b%_Z (last c%_lead)) ..)) (only printing) : polynomial_scope.`
