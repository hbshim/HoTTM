# Factorization

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v)

```text
Require Import HoTTM.Mathematics.Algebra.Factorization.
```

## Definitions and results

### all_factors

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L15) · definition

```text
∏ {A : Type}, (A → Type) → Factors A → Type
```

### factor_count

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L17) · definition

```text
∏ {A : Type}, Factors A → N
```

### product

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L19) · definition

```text
∏ R : CommutativeRing, Factors R → R
```

### append_factors

[Line 22](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L22) · definition

```text
∏ {A : Type}, Factors A → Factors A → Factors A
```

### all_append

[Line 24](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L24) · definition

```text
∏ {A : Type} (P : A → Type) (xs ys : Factors A),
all_factors P xs → all_factors P ys → all_factors P (append_factors xs ys)
```

### product_append

[Line 31](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L31) · definition

```text
∏ (R : CommutativeRing) (xs ys : Factors R),
product R (append_factors xs ys) =
CommutativeRing.mul R (product R xs) (product R ys)
```

### removal_count

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L52) · definition

```text
∏ {A : Type} {x : A} {ys zs : Factors A},
Removal x ys zs → factor_count ys = Nat.succ (factor_count zs)
```

### matching_count

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L56) · definition

```text
∏ {A B : Type} {r : A → B → Type} {xs : Factors A} {ys : Factors B},
Matching r xs ys → factor_count xs = factor_count ys
```

### all_remove

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L63) · definition

```text
∏ {A : Type} (P : A → Type) {y : A} {ys zs : Factors A},
Removal y ys zs → all_factors P ys → all_factors P zs
```

### removal_product

[Line 68](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L68) · definition

```text
∏ (R : CommutativeRing) {y : R} {ys zs : Factors R},
Removal y ys zs → product R ys = CommutativeRing.mul R y (product R zs)
```

### factor_at

[Line 95](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L95) · definition

```text
∏ {A : Type} (xs : Factors A), Fin (factor_count xs) → A
```

### extend_indices

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L99) · definition

```text
∏ {n m : N}, (Fin n → Fin m) → Fin (Nat.succ n) → Fin (Nat.succ m)
```

### extend_bijection

[Line 101](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L101) · definition

```text
∏ {n m : N}, Fin n ≃ Fin m → Fin (Nat.succ n) ≃ Fin (Nat.succ m)
```

### transpose_indices

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L109) · definition

```text
∏ {n : N}, Fin (Nat.succ (Nat.succ n)) → Fin (Nat.succ (Nat.succ n))
```

### transpose_twice

[Line 111](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L111) · definition

```text
∏ {n : N} (i : Fin (Nat.succ (Nat.succ n))),
transpose_indices (transpose_indices i) = i
```

### transpose_bijection

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L113) · definition

```text
∏ n : N, Fin (Nat.succ (Nat.succ n)) ≃ Fin (Nat.succ (Nat.succ n))
```

### IndexMatching

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L117) · definition

```text
∏ {A B : Type}, (A → B → Type) → Factors A → Factors B → Type
```

### extend_matching

[Line 121](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L121) · definition

```text
∏ {A B : Type} {r : A → B → Type} {x : A} {y : B} {xs : Factors A}
{ys : Factors B},
r x y → IndexMatching r xs ys → IndexMatching r (cons x xs) (cons y ys)
```

### follow_matching

[Line 125](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L125) · definition

```text
∏ {A B : Type} {r : A → B → Type} {xs : Factors A} {ys zs : Factors B},
IndexMatching r xs ys → IndexMatching eq ys zs → IndexMatching r xs zs
```

### removal_indices

[Line 130](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L130) · definition

```text
∏ {A : Type} {y : A} {ys zs : Factors A},
Removal y ys zs → IndexMatching eq (cons y zs) ys
```

### matching_bijection

[Line 141](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L141) · definition

```text
∏ {A B : Type} {r : A → B → Type} {xs : Factors A} {ys : Factors B},
Matching r xs ys → IndexMatching r xs ys
```

### map_factors

[Line 149](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L149) · definition

```text
∏ {A B : Type}, (A → B) → Factors A → Factors B
```

### all_map

[Line 151](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L151) · definition

```text
∏ {A B : Type} (f : A → B) (P : A → Type) (Q : B → Type),
(∏ a : A, P a → Q (f a))
→ ∏ xs : Factors A, all_factors P xs → all_factors Q (map_factors f xs)
```

### natural_product

[Line 155](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L155) · definition

```text
Factors N → N
```

### map_removal

[Line 158](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L158) · definition

```text
∏ {A B : Type} (f : A → B) {y : A} {ys zs : Factors A},
Removal y ys zs → Removal (f y) (map_factors f ys) (map_factors f zs)
```

### map_matching

[Line 162](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L162) · definition

```text
∏ {A B C D : Type} (f : A → C) (g : B → D) {r : A → B → Type} {s : C → D → Type},
(∏ (a : A) (b : B), r a b → s (f a) (g b))
→ ∏ {xs : Factors A} {ys : Factors B},
  Matching r xs ys → Matching s (map_factors f xs) (map_factors g ys)
```

## Structures and generated fields

### Factorization.Factorization

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · inductive

```text
∏ R : CommutativeRing, R → Type
```

### Factorization.Build_Factorization

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · constructor

```text
∏ (R : CommutativeRing) (x coefficient : R),
Divisibility.unit R coefficient
→ ∏ factors : Factors R,
  all_factors (irreducible R) factors
  → x = CommutativeRing.mul R coefficient (product R factors) → Factorization R x
```

### Factorization.Factorization_rect

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ (R : CommutativeRing) (x : R) (P : Factorization R x → Type),
(∏ (coefficient : R) (invertible : Divisibility.unit R coefficient)
 (factors : Factors R) (irreducibles : all_factors (irreducible R) factors)
 (evaluates : x = CommutativeRing.mul R coefficient (product R factors)),
 P
   {|
     Factorization.coefficient := coefficient;
     Factorization.invertible := invertible;
     Factorization.factors := factors;
     Factorization.irreducibles := irreducibles;
     Factorization.evaluates := evaluates
   |})
→ ∏ f0 : Factorization R x, P f0
```

### Factorization.Factorization_ind

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ (R : CommutativeRing) (x : R) (P : Factorization R x → Prop),
(∏ (coefficient : R) (invertible : Divisibility.unit R coefficient)
 (factors : Factors R) (irreducibles : all_factors (irreducible R) factors)
 (evaluates : x = CommutativeRing.mul R coefficient (product R factors)),
 P
   {|
     Factorization.coefficient := coefficient;
     Factorization.invertible := invertible;
     Factorization.factors := factors;
     Factorization.irreducibles := irreducibles;
     Factorization.evaluates := evaluates
   |})
→ ∏ f0 : Factorization R x, P f0
```

### Factorization.Factorization_rec

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ (R : CommutativeRing) (x : R) (P : Factorization R x → Set),
(∏ (coefficient : R) (invertible : Divisibility.unit R coefficient)
 (factors : Factors R) (irreducibles : all_factors (irreducible R) factors)
 (evaluates : x = CommutativeRing.mul R coefficient (product R factors)),
 P
   {|
     Factorization.coefficient := coefficient;
     Factorization.invertible := invertible;
     Factorization.factors := factors;
     Factorization.irreducibles := irreducibles;
     Factorization.evaluates := evaluates
   |})
→ ∏ f0 : Factorization R x, P f0
```

### Factorization.Factorization_sind

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ (R : CommutativeRing) (x : R) (P : Factorization R x → SProp),
(∏ (coefficient : R) (invertible : Divisibility.unit R coefficient)
 (factors : Factors R) (irreducibles : all_factors (irreducible R) factors)
 (evaluates : x = CommutativeRing.mul R coefficient (product R factors)),
 P
   {|
     Factorization.coefficient := coefficient;
     Factorization.invertible := invertible;
     Factorization.factors := factors;
     Factorization.irreducibles := irreducibles;
     Factorization.evaluates := evaluates
   |})
→ ∏ f0 : Factorization R x, P f0
```

### Factorization.coefficient

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ {R : CommutativeRing} {x : R}, Factorization R x → R
```

### Factorization.invertible

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ {R : CommutativeRing} {x : R} (f : Factorization R x),
Divisibility.unit R (Factorization.coefficient f)
```

### Factorization.factors

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ {R : CommutativeRing} {x : R}, Factorization R x → Factors R
```

### Factorization.irreducibles

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ {R : CommutativeRing} {x : R} (f : Factorization R x),
all_factors (irreducible R) (Factorization.factors f)
```

### Factorization.evaluates

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ {R : CommutativeRing} {x : R} (f : Factorization R x),
x =
CommutativeRing.mul R (Factorization.coefficient f)
  (product R (Factorization.factors f))
```

### Factorization.coefficient_pred

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ R : CommutativeRing, R → R → Type
```

### Factorization.invertible_pred

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ R : CommutativeRing,
R → ∏ coefficient : R, Divisibility.unit R coefficient → Type
```

### Factorization.factors_pred

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ R : CommutativeRing, R → Factors R → Type
```

### Factorization.irreducibles_pred

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ R : CommutativeRing,
R → ∏ factors : Factors R, all_factors (irreducible R) factors → Type
```

### Factorization.pred

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L79) · definition

```text
∏ (R : CommutativeRing) (x coefficient : R) (factors : Factors R),
x = CommutativeRing.mul R coefficient (product R factors) → Type
```

### UniqueFactorizationDomainStructure.UniqueFactorizationDomainStructure

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · inductive

```text
CommutativeRing → Type
```

### UniqueFactorizationDomainStructure.Build_UniqueFactorizationDomainStructure

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · constructor

```text
∏ R : CommutativeRing,
IntegralDomainStructure R
→ (∏ x : R, (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x))
  → (∏ x : R,
     (x = CommutativeRing.zero R → 0)
     → ∏ f g : Factorization R x,
       PropTrunc
         (Matching (associated R) (Factorization.factors f)
            (Factorization.factors g)))
    → UniqueFactorizationDomainStructure R
```

### UniqueFactorizationDomainStructure.UniqueFactorizationDomainStructure_rect

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ (R : CommutativeRing) (P : UniqueFactorizationDomainStructure R → Type),
(∏ (domain : IntegralDomainStructure R)
 (existence : ∏ x : R,
              (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x))
 (uniqueness : ∏ x : R,
               (x = CommutativeRing.zero R → 0)
               → ∏ f g : Factorization R x,
                 PropTrunc
                   (Matching (associated R) (Factorization.factors f)
                      (Factorization.factors g))),
 P
   {|
     UniqueFactorizationDomainStructure.domain := domain;
     UniqueFactorizationDomainStructure.existence := existence;
     UniqueFactorizationDomainStructure.uniqueness := uniqueness
   |})
→ ∏ u : UniqueFactorizationDomainStructure R, P u
```

### UniqueFactorizationDomainStructure.UniqueFactorizationDomainStructure_ind

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ (R : CommutativeRing) (P : UniqueFactorizationDomainStructure R → Prop),
(∏ (domain : IntegralDomainStructure R)
 (existence : ∏ x : R,
              (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x))
 (uniqueness : ∏ x : R,
               (x = CommutativeRing.zero R → 0)
               → ∏ f g : Factorization R x,
                 PropTrunc
                   (Matching (associated R) (Factorization.factors f)
                      (Factorization.factors g))),
 P
   {|
     UniqueFactorizationDomainStructure.domain := domain;
     UniqueFactorizationDomainStructure.existence := existence;
     UniqueFactorizationDomainStructure.uniqueness := uniqueness
   |})
→ ∏ u : UniqueFactorizationDomainStructure R, P u
```

### UniqueFactorizationDomainStructure.UniqueFactorizationDomainStructure_rec

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ (R : CommutativeRing) (P : UniqueFactorizationDomainStructure R → Set),
(∏ (domain : IntegralDomainStructure R)
 (existence : ∏ x : R,
              (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x))
 (uniqueness : ∏ x : R,
               (x = CommutativeRing.zero R → 0)
               → ∏ f g : Factorization R x,
                 PropTrunc
                   (Matching (associated R) (Factorization.factors f)
                      (Factorization.factors g))),
 P
   {|
     UniqueFactorizationDomainStructure.domain := domain;
     UniqueFactorizationDomainStructure.existence := existence;
     UniqueFactorizationDomainStructure.uniqueness := uniqueness
   |})
→ ∏ u : UniqueFactorizationDomainStructure R, P u
```

### UniqueFactorizationDomainStructure.UniqueFactorizationDomainStructure_sind

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ (R : CommutativeRing) (P : UniqueFactorizationDomainStructure R → SProp),
(∏ (domain : IntegralDomainStructure R)
 (existence : ∏ x : R,
              (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x))
 (uniqueness : ∏ x : R,
               (x = CommutativeRing.zero R → 0)
               → ∏ f g : Factorization R x,
                 PropTrunc
                   (Matching (associated R) (Factorization.factors f)
                      (Factorization.factors g))),
 P
   {|
     UniqueFactorizationDomainStructure.domain := domain;
     UniqueFactorizationDomainStructure.existence := existence;
     UniqueFactorizationDomainStructure.uniqueness := uniqueness
   |})
→ ∏ u : UniqueFactorizationDomainStructure R, P u
```

### UniqueFactorizationDomainStructure.domain

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ {R : CommutativeRing},
UniqueFactorizationDomainStructure R → IntegralDomainStructure R
```

### UniqueFactorizationDomainStructure.existence

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ {R : CommutativeRing},
UniqueFactorizationDomainStructure R
→ ∏ x : R, (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x)
```

### UniqueFactorizationDomainStructure.uniqueness

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ {R : CommutativeRing},
UniqueFactorizationDomainStructure R
→ ∏ x : R,
  (x = CommutativeRing.zero R → 0)
  → ∏ f g : Factorization R x,
    PropTrunc
      (Matching (associated R) (Factorization.factors f) (Factorization.factors g))
```

### UniqueFactorizationDomainStructure.domain_pred

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ R : CommutativeRing, IntegralDomainStructure R → Type
```

### UniqueFactorizationDomainStructure.existence_pred

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ R : CommutativeRing,
(∏ x : R, (x = CommutativeRing.zero R → 0) → PropTrunc (Factorization R x)) → Type
```

### UniqueFactorizationDomainStructure.pred

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L87) · definition

```text
∏ R : CommutativeRing,
(∏ x : R,
 (x = CommutativeRing.zero R → 0)
 → ∏ f g : Factorization R x,
   PropTrunc
     (Matching (associated R) (Factorization.factors f) (Factorization.factors g)))
→ Type
```

## Inductives and rules

### Factors

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · inductive

```text
Type → Type
```

### empty

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · constructor

```text
∏ {A : Type}, Factors A
```

### cons

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · constructor

```text
∏ {A : Type}, A → Factors A → Factors A
```

### Factors_rect

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · definition

```text
∏ (A : Type) (P : Factors A → Type),
P empty → (∏ (a : A) (f : Factors A), P f → P (cons a f)) → ∏ f : Factors A, P f
```

### Factors_ind

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · definition

```text
∏ (A : Type) (P : Factors A → Prop),
P empty → (∏ (a : A) (f : Factors A), P f → P (cons a f)) → ∏ f : Factors A, P f
```

### Factors_rec

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · definition

```text
∏ (A : Type) (P : Factors A → Set),
P empty → (∏ (a : A) (f : Factors A), P f → P (cons a f)) → ∏ f : Factors A, P f
```

### Factors_sind

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L9) · definition

```text
∏ (A : Type) (P : Factors A → SProp),
P empty → (∏ (a : A) (f : Factors A), P f → P (cons a f)) → ∏ f : Factors A, P f
```

### Removal

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · inductive

```text
∏ {A : Type}, A → Factors A → Factors A → Type
```

### remove_head

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · constructor

```text
∏ {A : Type} {x : A} (xs : Factors A), Removal x (cons x xs) xs
```

### remove_later

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · constructor

```text
∏ {A : Type} {x : A} (y : A) {xs zs : Factors A},
Removal x xs zs → Removal x (cons y xs) (cons y zs)
```

### Removal_rect

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · definition

```text
∏ (A : Type) (x : A) (P : ∏ f f0 : Factors A, Removal x f f0 → Type),
(∏ xs : Factors A, P (cons x xs) xs (remove_head xs))
→ (∏ (y : A) (xs zs : Factors A) (r : Removal x xs zs),
   P xs zs r → P (cons y xs) (cons y zs) (remove_later y r))
  → ∏ (f f0 : Factors A) (r : Removal x f f0), P f f0 r
```

### Removal_ind

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · definition

```text
∏ (A : Type) (x : A) (P : ∏ f f0 : Factors A, Removal x f f0 → Prop),
(∏ xs : Factors A, P (cons x xs) xs (remove_head xs))
→ (∏ (y : A) (xs zs : Factors A) (r : Removal x xs zs),
   P xs zs r → P (cons y xs) (cons y zs) (remove_later y r))
  → ∏ (f f0 : Factors A) (r : Removal x f f0), P f f0 r
```

### Removal_rec

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · definition

```text
∏ (A : Type) (x : A) (P : ∏ f f0 : Factors A, Removal x f f0 → Set),
(∏ xs : Factors A, P (cons x xs) xs (remove_head xs))
→ (∏ (y : A) (xs zs : Factors A) (r : Removal x xs zs),
   P xs zs r → P (cons y xs) (cons y zs) (remove_later y r))
  → ∏ (f f0 : Factors A) (r : Removal x f f0), P f f0 r
```

### Removal_sind

[Line 39](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L39) · definition

```text
∏ (A : Type) (x : A) (P : ∏ f f0 : Factors A, Removal x f f0 → SProp),
(∏ xs : Factors A, P (cons x xs) xs (remove_head xs))
→ (∏ (y : A) (xs zs : Factors A) (r : Removal x xs zs),
   P xs zs r → P (cons y xs) (cons y zs) (remove_later y r))
  → ∏ (f f0 : Factors A) (r : Removal x f f0), P f f0 r
```

### Matching

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · inductive

```text
∏ {A B : Type}, (A → B → Type) → Factors A → Factors B → Type
```

### match_empty

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · constructor

```text
∏ {A B : Type} {related : A → B → Type}, Matching related empty empty
```

### match_cons

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · constructor

```text
∏ {A B : Type} {related : A → B → Type} {x : A} {y : B} {xs : Factors A}
{ys zs : Factors B},
related x y
→ Removal y ys zs → Matching related xs zs → Matching related (cons x xs) ys
```

### Matching_rect

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · definition

```text
∏ (A B : Type) (related : A → B → Type)
(P : ∏ (f : Factors A) (f0 : Factors B), Matching related f f0 → Type),
P empty empty match_empty
→ (∏ (x : A) (y : B) (xs : Factors A) (ys zs : Factors B) (r : related x y)
   (r0 : Removal y ys zs) (m : Matching related xs zs),
   P xs zs m → P (cons x xs) ys (match_cons r r0 m))
  → ∏ (f : Factors A) (f0 : Factors B) (m : Matching related f f0), P f f0 m
```

### Matching_ind

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · definition

```text
∏ (A B : Type) (related : A → B → Type)
(P : ∏ (f : Factors A) (f0 : Factors B), Matching related f f0 → Prop),
P empty empty match_empty
→ (∏ (x : A) (y : B) (xs : Factors A) (ys zs : Factors B) (r : related x y)
   (r0 : Removal y ys zs) (m : Matching related xs zs),
   P xs zs m → P (cons x xs) ys (match_cons r r0 m))
  → ∏ (f : Factors A) (f0 : Factors B) (m : Matching related f f0), P f f0 m
```

### Matching_rec

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · definition

```text
∏ (A B : Type) (related : A → B → Type)
(P : ∏ (f : Factors A) (f0 : Factors B), Matching related f f0 → Set),
P empty empty match_empty
→ (∏ (x : A) (y : B) (xs : Factors A) (ys zs : Factors B) (r : related x y)
   (r0 : Removal y ys zs) (m : Matching related xs zs),
   P xs zs m → P (cons x xs) ys (match_cons r r0 m))
  → ∏ (f : Factors A) (f0 : Factors B) (m : Matching related f f0), P f f0 m
```

### Matching_sind

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L45) · definition

```text
∏ (A B : Type) (related : A → B → Type)
(P : ∏ (f : Factors A) (f0 : Factors B), Matching related f f0 → SProp),
P empty empty match_empty
→ (∏ (x : A) (y : B) (xs : Factors A) (ys zs : Factors B) (r : related x y)
   (r0 : Removal y ys zs) (m : Matching related xs zs),
   P xs zs m → P (cons x xs) ys (match_cons r r0 m))
  → ∏ (f : Factors A) (f0 : Factors B) (m : Matching related f f0), P f f0 m
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Factorization.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`
