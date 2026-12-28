# EuclideanDomain

[Computing with integers](../Integers.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Arithmetic/EuclideanDomain.v)

```text
Require Import HoTTM.Mathematics.Arithmetic.EuclideanDomain.
```

## Definitions and results

### Euclidean.partial_block

[Line 11](../../../Mathematics/Arithmetic/EuclideanDomain.v#L11) · definition

```text
∏ n q d : ℕ,
count n d =
{| Counter.quotient := q; Counter.remainder := 0; Counter.complement := d |}
→ ∏ r t : ℕ,
  r + t = d
  → count (n + r) d =
    {| Counter.quotient := q; Counter.remainder := r; Counter.complement := t |}
```

### Euclidean.whole_blocks

[Line 23](../../../Mathematics/Arithmetic/EuclideanDomain.v#L23) · definition

```text
∏ q d : ℕ,
count (nat_mul (Nat.succ d) q) d =
{| Counter.quotient := q; Counter.remainder := 0; Counter.complement := d |}
```

### Euclidean.count_spec

[Line 35](../../../Mathematics/Arithmetic/EuclideanDomain.v#L35) · definition

```text
∏ n d q r t : ℕ,
n = nat_mul (Nat.succ d) q + r
→ Nat.succ r + t = Nat.succ d
  → count n d =
    {| Counter.quotient := q; Counter.remainder := r; Counter.complement := t |}
```

### Euclidean.natural_agreement

[Line 43](../../../Mathematics/Arithmetic/EuclideanDomain.v#L43) · definition

```text
∏ n d : ℕ,
divmod n (Nat.succ d) (signed_nonzero (Integer.positive d)) =
((natural_division n d).1, (natural_division n d).2.1)
```

### Euclidean.valid

[Line 54](../../../Mathematics/Arithmetic/EuclideanDomain.v#L54) · definition

```text
ℤ → ℤ → ℤ × ℕ → Type
```

### Euclidean.natural_valid

[Line 57](../../../Mathematics/Arithmetic/EuclideanDomain.v#L57) · definition

```text
∏ n d : ℕ, Euclidean.valid n (Nat.succ d) (natural n d)
```

### Euclidean.add_back

[Line 71](../../../Mathematics/Arithmetic/EuclideanDomain.v#L71) · definition

```text
∏ n t : ℕ, (- n)%Z = (- (n + t)%nat + t)%Z
```

### Euclidean.negative_valid

[Line 84](../../../Mathematics/Arithmetic/EuclideanDomain.v#L84) · definition

```text
∏ n d : ℕ,
Euclidean.valid (- Nat.succ n) (Nat.succ d) (by_positive (- Nat.succ n) d)
```

### Euclidean.by_positive_valid

[Line 104](../../../Mathematics/Arithmetic/EuclideanDomain.v#L104) · definition

```text
∏ (a : ℤ) (d : ℕ), Euclidean.valid a (Nat.succ d) (by_positive a d)
```

### Euclidean.change_sign

[Line 113](../../../Mathematics/Arithmetic/EuclideanDomain.v#L113) · definition

```text
∏ (d : ℕ) (q : ℤ), (Nat.succ d * q)%Z = (- Nat.succ d * - q)%Z
```

### Euclidean.divmod_valid

[Line 117](../../../Mathematics/Arithmetic/EuclideanDomain.v#L117) · definition

```text
∏ (a b : ℤ) (nz : b = 0%Z → 0), Euclidean.valid a b (divmod a b nz)
```

### Euclidean.remainder_bounds

[Line 126](../../../Mathematics/Arithmetic/EuclideanDomain.v#L126) · definition

```text
∏ (a b : ℤ) (nz : b = 0%Z → 0),
let r := (divmod a b nz).2 in (0 ≤ r) × (Integer.magnitude b > r)%nat_compare
```

### integer_euclidean_domain

[Line 143](../../../Mathematics/Arithmetic/EuclideanDomain.v#L143) · definition

```text
EuclideanDomainStructure SignedRing.ring
```

### FormalDivision.signed_result

[Line 167](../../../Mathematics/Arithmetic/EuclideanDomain.v#L167) · definition

```text
ℤ → ℤ → Type
```

### FormalDivision.result

[Line 169](../../../Mathematics/Arithmetic/EuclideanDomain.v#L169) · definition

```text
Integer → Integer → Type
```

### FormalDivision.reverse_zero

[Line 172](../../../Mathematics/Arithmetic/EuclideanDomain.v#L172) · definition

```text
Comparison.reverse Comparison.old_zero 0%Z
```

### FormalDivision.send

[Line 177](../../../Mathematics/Arithmetic/EuclideanDomain.v#L177) · definition

```text
∏ (u : Integer) (a : ℤ),
Comparison.reverse u a
→ ∏ (v : Integer) (b : ℤ),
  Comparison.reverse v b
  → FormalDivision.signed_result a b → FormalDivision.result u v
```

### FormalDivision.result_graph

[Line 189](../../../Mathematics/Arithmetic/EuclideanDomain.v#L189) · definition

```text
∏ (u : Integer) (a : ℤ),
Comparison.reverse u a
→ ∏ (v : Integer) (b : ℤ),
  Comparison.reverse v b
  → Param01.Rel (FormalDivision.result u v) (FormalDivision.signed_result a b)
```

### FormalDivision.division

[Line 195](../../../Mathematics/Arithmetic/EuclideanDomain.v#L195) · definition

```text
∏ u v : Integer, (v = Comparison.old_zero → 0) → FormalDivision.result u v
```

## Structures and generated fields

### EuclideanDomainStructure.EuclideanDomainStructure

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · inductive

```text
CommutativeRing → Type
```

### EuclideanDomainStructure.Build_EuclideanDomainStructure

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · constructor

```text
∏ R : CommutativeRing,
IntegralDomainStructure R
→ ∏ measure : R → ℕ,
  (∏ a b : R,
   (b = CommutativeRing.zero R → 0)
   → measure a ≤ measure (CommutativeRing.mul R a b))
  → (∏ a b : R,
     (b = CommutativeRing.zero R → 0)
     → ∑ q r : R,
       (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
       × (measure b > measure r)%nat_compare)
    → EuclideanDomainStructure R
```

### EuclideanDomainStructure.EuclideanDomainStructure_rect

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (P : EuclideanDomainStructure R → Type),
(∏ (domain : IntegralDomainStructure R) (measure : R → ℕ)
 (nondecrease : ∏ a b : R,
                (b = CommutativeRing.zero R → 0)
                → measure a ≤ measure (CommutativeRing.mul R a b))
 (division : ∏ a b : R,
             (b = CommutativeRing.zero R → 0)
             → ∑ q r : R,
               (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
               × (measure b > measure r)%nat_compare),
 P
   {|
     EuclideanDomainStructure.domain := domain;
     EuclideanDomainStructure.measure := measure;
     EuclideanDomainStructure.nondecrease := nondecrease;
     EuclideanDomainStructure.division := division
   |})
→ ∏ e : EuclideanDomainStructure R, P e
```

### EuclideanDomainStructure.EuclideanDomainStructure_ind

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (P : EuclideanDomainStructure R → Prop),
(∏ (domain : IntegralDomainStructure R) (measure : R → ℕ)
 (nondecrease : ∏ a b : R,
                (b = CommutativeRing.zero R → 0)
                → measure a ≤ measure (CommutativeRing.mul R a b))
 (division : ∏ a b : R,
             (b = CommutativeRing.zero R → 0)
             → ∑ q r : R,
               (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
               × (measure b > measure r)%nat_compare),
 P
   {|
     EuclideanDomainStructure.domain := domain;
     EuclideanDomainStructure.measure := measure;
     EuclideanDomainStructure.nondecrease := nondecrease;
     EuclideanDomainStructure.division := division
   |})
→ ∏ e : EuclideanDomainStructure R, P e
```

### EuclideanDomainStructure.EuclideanDomainStructure_rec

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (P : EuclideanDomainStructure R → Set),
(∏ (domain : IntegralDomainStructure R) (measure : R → ℕ)
 (nondecrease : ∏ a b : R,
                (b = CommutativeRing.zero R → 0)
                → measure a ≤ measure (CommutativeRing.mul R a b))
 (division : ∏ a b : R,
             (b = CommutativeRing.zero R → 0)
             → ∑ q r : R,
               (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
               × (measure b > measure r)%nat_compare),
 P
   {|
     EuclideanDomainStructure.domain := domain;
     EuclideanDomainStructure.measure := measure;
     EuclideanDomainStructure.nondecrease := nondecrease;
     EuclideanDomainStructure.division := division
   |})
→ ∏ e : EuclideanDomainStructure R, P e
```

### EuclideanDomainStructure.EuclideanDomainStructure_sind

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (P : EuclideanDomainStructure R → SProp),
(∏ (domain : IntegralDomainStructure R) (measure : R → ℕ)
 (nondecrease : ∏ a b : R,
                (b = CommutativeRing.zero R → 0)
                → measure a ≤ measure (CommutativeRing.mul R a b))
 (division : ∏ a b : R,
             (b = CommutativeRing.zero R → 0)
             → ∑ q r : R,
               (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
               × (measure b > measure r)%nat_compare),
 P
   {|
     EuclideanDomainStructure.domain := domain;
     EuclideanDomainStructure.measure := measure;
     EuclideanDomainStructure.nondecrease := nondecrease;
     EuclideanDomainStructure.division := division
   |})
→ ∏ e : EuclideanDomainStructure R, P e
```

### EuclideanDomainStructure.domain

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ {R : CommutativeRing}, EuclideanDomainStructure R → IntegralDomainStructure R
```

### EuclideanDomainStructure.measure

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ {R : CommutativeRing}, EuclideanDomainStructure R → R → ℕ
```

### EuclideanDomainStructure.nondecrease

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ {R : CommutativeRing} (e : EuclideanDomainStructure R) (a b : R),
(b = CommutativeRing.zero R → 0)
→ EuclideanDomainStructure.measure e a
  ≤ EuclideanDomainStructure.measure e (CommutativeRing.mul R a b)
```

### EuclideanDomainStructure.division

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ {R : CommutativeRing} (e : EuclideanDomainStructure R) (a b : R),
(b = CommutativeRing.zero R → 0)
→ ∑ q r : R,
  (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
  × (EuclideanDomainStructure.measure e b > EuclideanDomainStructure.measure e r)%nat_compare
```

### EuclideanDomainStructure.domain_pred

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ R : CommutativeRing, IntegralDomainStructure R → Type
```

### EuclideanDomainStructure.measure_pred

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ R : CommutativeRing, (R → ℕ) → Type
```

### EuclideanDomainStructure.nondecrease_pred

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (measure : R → ℕ),
(∏ a b : R,
 (b = CommutativeRing.zero R → 0) → measure a ≤ measure (CommutativeRing.mul R a b))
→ Type
```

### EuclideanDomainStructure.pred

[Line 134](../../../Mathematics/Arithmetic/EuclideanDomain.v#L134) · definition

```text
∏ (R : CommutativeRing) (measure : R → ℕ),
(∏ a b : R,
 (b = CommutativeRing.zero R → 0)
 → ∑ q r : R,
   (a = CommutativeRing.add R (CommutativeRing.mul R b q) r)
   × (measure b > measure r)%nat_compare)
→ Type
```

## Transfer helpers

### FormalDivision.reverse_weakened_to_33

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param33.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_32a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param32a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_32b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param32b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_31

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param31.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_30

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param30.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a3

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a3.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a2a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a2a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a2b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a2b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a1

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a1.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a0

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a0.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b3

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b3.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b2a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b2a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b2b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b2b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b1

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b1.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b0

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b0.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_13

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param13.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_12a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param12a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_12b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param12b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_11

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param11.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_10

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param10.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_03

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param03.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_02a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param02a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_02b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param02b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_01

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param01.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_00

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param00.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_43

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param43.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_42a

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param42a.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_42b

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param42b.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_41

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param41.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_40

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param40.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_34

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param34.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2a4

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2a4.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_2b4

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param2b4.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_14

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param14.Rel Integer ℤ
```

### FormalDivision.reverse_weakened_to_04

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param04.Rel Integer ℤ
```

### FormalDivision.empty_graph_weakened_to_00

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
Param00.Rel 0 0
```

### FormalDivision.result_graph_weakened_to_00

[Line 191](../../../Mathematics/Arithmetic/EuclideanDomain.v#L191) · definition

```text
∏ (u : Integer) (a : ℤ),
Comparison.reverse u a
→ ∏ (v : Integer) (b : ℤ),
  Comparison.reverse v b
  → Param00.Rel (FormalDivision.result u v) (FormalDivision.signed_result a b)
```
