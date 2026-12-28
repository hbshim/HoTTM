# FiniteTypes

[Prime factors and finite fields](../Applications.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/FiniteTypes.v)

```text
Require Import HoTTM.Mathematics.FiniteTypes.
```

## Definitions and results

### Enumeration

[Line 7](../../../Mathematics/FiniteTypes.v#L7) · definition

```text
Type → Type
```

### is_finite

[Line 9](../../../Mathematics/FiniteTypes.v#L9) · definition

```text
Type → Type
```

### reindex_enumeration

[Line 14](../../../Mathematics/FiniteTypes.v#L14) · definition

```text
∏ {A B : Type}, A ≃ B → ∏ {n : N}, B ≃ Fin n → A ≃ Fin n
```

### finite_under_equiv

[Line 22](../../../Mathematics/FiniteTypes.v#L22) · definition

```text
∏ {A B : Type}, A ≃ B → is_finite A → is_finite B
```

### fin_value

[Line 26](../../../Mathematics/FiniteTypes.v#L26) · definition

```text
∏ {n : N}, Fin n → N
```

### fin_value_injective

[Line 28](../../../Mathematics/FiniteTypes.v#L28) · definition

```text
∏ (n : N) (i j : Fin n), fin_value i = fin_value j → i = j
```

### fin_decides_equality

[Line 40](../../../Mathematics/FiniteTypes.v#L40) · definition

```text
∏ n : N, equality_decision (Fin n)
```

### enumeration_decides_equality

[Line 43](../../../Mathematics/FiniteTypes.v#L43) · definition

```text
∏ {A : Type}, Enumeration A → equality_decision A
```

### finite_is_set

[Line 46](../../../Mathematics/FiniteTypes.v#L46) · definition

```text
∏ {A : Type}, is_finite A → is_set A
```

### finite_decides_equality

[Line 55](../../../Mathematics/FiniteTypes.v#L55) · definition

```text
∏ {A : Type}, is_finite A → equality_decision A
```

### exchange

[Line 61](../../../Mathematics/FiniteTypes.v#L61) · definition

```text
∏ {A : Type}, equality_decision A → A → A → A → A
```

### exchange_left

[Line 62](../../../Mathematics/FiniteTypes.v#L62) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b : A), exchange dec a b a = b
```

### exchange_right

[Line 63](../../../Mathematics/FiniteTypes.v#L63) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b : A), exchange dec a b b = a
```

### exchange_fixed

[Line 69](../../../Mathematics/FiniteTypes.v#L69) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b x : A),
unequal x a → unequal x b → exchange dec a b x = x
```

### exchange_twice

[Line 71](../../../Mathematics/FiniteTypes.v#L71) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b x : A),
exchange dec a b (exchange dec a b x) = x
```

### transposition

[Line 79](../../../Mathematics/FiniteTypes.v#L79) · definition

```text
∏ {A : Type}, equality_decision A → A → A → A ≃ A
```

### next_not_first

[Line 84](../../../Mathematics/FiniteTypes.v#L84) · definition

```text
∏ {n : N} (i : Fin n), unequal (Nat.next i) Nat.first
```

### tail_index

[Line 86](../../../Mathematics/FiniteTypes.v#L86) · definition

```text
∏ {n : N} (j : Fin (Nat.succ n)), unequal j Nat.first → Fin n
```

### next_tail

[Line 88](../../../Mathematics/FiniteTypes.v#L88) · definition

```text
∏ {n : N} (j : Fin (Nat.succ n)) (h : unequal j Nat.first),
Nat.next (tail_index j h) = j
```

### finite_injection_bound

[Line 93](../../../Mathematics/FiniteTypes.v#L93) · definition

```text
∏ (n m : N) (f : Fin n → Fin m), injective f → n ≤ m
```

### fin_cardinality_unique

[Line 110](../../../Mathematics/FiniteTypes.v#L110) · definition

```text
∏ {m n : N}, Fin m ≃ Fin n → m = n
```

### cardinal_description

[Line 114](../../../Mathematics/FiniteTypes.v#L114) · definition

```text
Type → Type
```

### cardinal_description_is_prop

[Line 116](../../../Mathematics/FiniteTypes.v#L116) · definition

```text
∏ A : Type, is_prop (cardinal_description A)
```

### finite_cardinal_description

[Line 123](../../../Mathematics/FiniteTypes.v#L123) · definition

```text
∏ {A : Type}, is_finite A → cardinal_description A
```

### cardinal

[Line 125](../../../Mathematics/FiniteTypes.v#L125) · definition

```text
∏ {A : Type}, is_finite A → N
```

### cardinal_of_enumeration

[Line 126](../../../Mathematics/FiniteTypes.v#L126) · definition

```text
∏ {A : Type} (f : is_finite A) (n : N), A ≃ Fin n → cardinal f = n
```

### cardinal_eq_of_equiv

[Line 128](../../../Mathematics/FiniteTypes.v#L128) · definition

```text
∏ {A B : Type} (f : is_finite A) (g : is_finite B), A ≃ B → cardinal f = cardinal g
```

### sum_map

[Line 132](../../../Mathematics/FiniteTypes.v#L132) · definition

```text
∏ {A B C D : Type}, (A → C) → (B → D) → (A + B)%type → (C + D)%type
```

### sum_equivalence

[Line 134](../../../Mathematics/FiniteTypes.v#L134) · definition

```text
∏ {A B C D : Type}, A ≃ C → B ≃ D → A + B ≃ C + D
```

### fin_sum

[Line 141](../../../Mathematics/FiniteTypes.v#L141) · definition

```text
∏ n m : N, Fin n + Fin m ≃ Fin (n + m)
```

### finite_tuple

[Line 167](../../../Mathematics/FiniteTypes.v#L167) · definition

```text
Type → N → Type
```

### tabulate

[Line 170](../../../Mathematics/FiniteTypes.v#L170) · definition

```text
∏ {A : Type} (n : N), (Fin n → A) → finite_tuple A n
```

### tuple_entry

[Line 176](../../../Mathematics/FiniteTypes.v#L176) · definition

```text
∏ {A : Type} (n : N), finite_tuple A n → Fin n → A
```

### entry_tabulate

[Line 182](../../../Mathematics/FiniteTypes.v#L182) · definition

```text
∏ {A : Type} (n : N) (f : Fin n → A) (i : Fin n),
tuple_entry n (tabulate n f) i = f i
```

### tabulate_entry

[Line 191](../../../Mathematics/FiniteTypes.v#L191) · definition

```text
∏ {A : Type} (n : N) (t : finite_tuple A n), tabulate n (tuple_entry n t) = t
```

### finite_tuple_equiv

[Line 198](../../../Mathematics/FiniteTypes.v#L198) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n ≃ (Fin n → A)
```

### finite_tuple_identity

[Line 202](../../../Mathematics/FiniteTypes.v#L202) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n = (Fin n → A)
```

### update_entry

[Line 205](../../../Mathematics/FiniteTypes.v#L205) · definition

```text
∏ {A : Type} {n : N}, (Fin n → A) → Fin n → A → Fin n → A
```

### updated_entry

[Line 208](../../../Mathematics/FiniteTypes.v#L208) · definition

```text
∏ {A : Type} {n : N} (f : Fin n → A) (i : Fin n) (x : A), update_entry f i x i = x
```

### append_entries

[Line 216](../../../Mathematics/FiniteTypes.v#L216) · definition

```text
∏ {A : Type} {m n : N}, (Fin m → A) → (Fin n → A) → Fin (m + n) → A
```

### append_constant_entries

[Line 219](../../../Mathematics/FiniteTypes.v#L219) · definition

```text
∏ {A : Type} (m n : N) (x : A) (i : Fin (m + n)),
append_entries (λ _ : Fin m ↦ x) (λ _ : Fin n ↦ x) i = x
```

### sigma_fin_zero

[Line 223](../../../Mathematics/FiniteTypes.v#L223) · definition

```text
∏ P : Fin 0 → Type, (∑ i : Fin 0, P i) ≃ Fin 0
```

### sigma_fin_succ

[Line 227](../../../Mathematics/FiniteTypes.v#L227) · definition

```text
∏ {n : N} (P : Fin (Nat.succ n) → Type),
(∑ i : Fin (Nat.succ n), P i) ≃ P Nat.first + (∑ i : Fin n, P (Nat.next i))
```

### finite_sum

[Line 241](../../../Mathematics/FiniteTypes.v#L241) · definition

```text
∏ n : N, (Fin n → N) → N
```

### enumerate_sigma_fin

[Line 244](../../../Mathematics/FiniteTypes.v#L244) · definition

```text
∏ (n : N) (P : Fin n → Type) (w : ∏ i : Fin n, Enumeration (P i)),
(∑ i : Fin n, P i) ≃ Fin (finite_sum n (λ i : Fin n ↦ (w i).1))
```

### finite_choice_fin

[Line 254](../../../Mathematics/FiniteTypes.v#L254) · definition

```text
∏ (n : N) (P : Fin n → Type),
(∏ i : Fin n, PropTrunc (P i)) → PropTrunc (∏ i : Fin n, P i)
```

### finite_sigma

[Line 263](../../../Mathematics/FiniteTypes.v#L263) · definition

```text
∏ {A : Type},
is_finite A → ∏ P : A → Type, (∏ a : A, is_finite (P a)) → is_finite (∑ a : A, P a)
```

### search_fin

[Line 273](../../../Mathematics/FiniteTypes.v#L273) · definition

```text
∏ (n : N) (P : Fin n → Type),
(∏ i : Fin n, decidable (P i)) → decidable (∑ i : Fin n, P i)
```

### search_enumeration

[Line 284](../../../Mathematics/FiniteTypes.v#L284) · definition

```text
∏ {A : Type},
Enumeration A
→ ∏ P : A → Type, (∏ a : A, decidable (P a)) → decidable (∑ a : A, P a)
```

### prop_enumeration

[Line 290](../../../Mathematics/FiniteTypes.v#L290) · definition

```text
∏ P : HProp, decidable P → Enumeration P
```

### finite_subset

[Line 301](../../../Mathematics/FiniteTypes.v#L301) · definition

```text
∏ {A : Type},
is_finite A
→ ∏ P : A → HProp, (∏ a : A, decidable (P a)) → is_finite (∑ a : A, P a)
```

### repack_total

[Line 306](../../../Mathematics/FiniteTypes.v#L306) · definition

```text
∏ {A : Type} (P : A → Type), (∑ y, P y) ≃ (∑ y, P y)
```

### cardinal_sigma

[Line 314](../../../Mathematics/FiniteTypes.v#L314) · definition

```text
∏ {A : Type} {n : N} (e : Fin n ≃ A) (P : A → Type) (h : ∏ x : A, is_finite (P x))
(total : is_finite (∑ y, P y)),
cardinal total = finite_sum n (λ i : Fin n ↦ cardinal (h (e i)))
```

### sum_constant

[Line 326](../../../Mathematics/FiniteTypes.v#L326) · definition

```text
∏ n m : N, finite_sum n (λ _ : Fin n ↦ m) = n * m
```

### finite_product

[Line 328](../../../Mathematics/FiniteTypes.v#L328) · definition

```text
∏ {A B : Type}, is_finite A → is_finite B → is_finite (A × B)
```

### cardinal_product

[Line 330](../../../Mathematics/FiniteTypes.v#L330) · definition

```text
∏ {A B : Type} (f : is_finite A) (g : is_finite B),
cardinal (finite_product f g) = cardinal f * cardinal g
```

### select_preimage

[Line 338](../../../Mathematics/FiniteTypes.v#L338) · definition

```text
∏ {A B : Type},
Enumeration A
→ ∏ f : A → B, surjective f → equality_decision B → ∏ b : B, ∑ a : A, f a = b
```

### finite_surjective_image

[Line 346](../../../Mathematics/FiniteTypes.v#L346) · definition

```text
∏ {A B : Type} (f : A → B),
surjective f → is_finite A → equality_decision B → is_finite B
```

### quotient_decides_equality

[Line 364](../../../Mathematics/FiniteTypes.v#L364) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → equality_decision (SetQuotient (λ x y : A ↦ R x y))
```

### finite_quotient

[Line 367](../../../Mathematics/FiniteTypes.v#L367) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → is_finite A → is_finite (SetQuotient (λ x y : A ↦ R x y))
```

### quotient_representatives

[Line 369](../../../Mathematics/FiniteTypes.v#L369) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → Enumeration A → ∏ q : SetQuotient (λ x y : A ↦ R x y), ∑ a : A, quot a = q
```

### merely_quotient_representatives

[Line 371](../../../Mathematics/FiniteTypes.v#L371) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → is_finite A
    → PropTrunc (∏ q : SetQuotient (λ x y : A ↦ R x y), ∑ a : A, quot a = q)
```

### fin_bound

[Line 375](../../../Mathematics/FiniteTypes.v#L375) · definition

```text
∏ {n : N} (i : Fin n), (n > fin_value i)%nat_compare
```

### bounded_index

[Line 378](../../../Mathematics/FiniteTypes.v#L378) · definition

```text
∏ n k : N, (n > k)%nat_compare → Fin n
```

### bounded_value

[Line 384](../../../Mathematics/FiniteTypes.v#L384) · definition

```text
∏ (n k : N) (h : (n > k)%nat_compare), fin_value (bounded_index n k h) = k
```

### bounded_naturals

[Line 390](../../../Mathematics/FiniteTypes.v#L390) · definition

```text
∏ n : N, Fin n ≃ (∑ k : N, (n > k)%nat_compare)
```

### punctured

[Line 396](../../../Mathematics/FiniteTypes.v#L396) · definition

```text
∏ {A : Type}, A → Type
```

### restore_point

[Line 400](../../../Mathematics/FiniteTypes.v#L400) · definition

```text
∏ {A : Type} (a : A), (1 + punctured a)%type → A
```

### split_point

[Line 401](../../../Mathematics/FiniteTypes.v#L401) · definition

```text
∏ {A : Type} (a x : A), decidable (x = a) → (1 + punctured a)%type
```

### restore_split

[Line 403](../../../Mathematics/FiniteTypes.v#L403) · definition

```text
∏ {A : Type} (a x : A) (d : decidable (x = a)),
restore_point a (split_point a x d) = x
```

### split_at_point

[Line 405](../../../Mathematics/FiniteTypes.v#L405) · definition

```text
∏ {A : Type} (a : A) (d : decidable (a = a)), Sum.inl One.pt = split_point a a d
```

### split_away

[Line 407](../../../Mathematics/FiniteTypes.v#L407) · definition

```text
∏ {A : Type} (a x : A) (h : unequal x a) (d : decidable (x = a)),
Sum.inr (x, h) = split_point a x d
```

### point_and_complement

[Line 411](../../../Mathematics/FiniteTypes.v#L411) · definition

```text
∏ {A : Type} (a : A), equality_decision A → 1 + punctured a ≃ A
```

### cardinal_punctured

[Line 418](../../../Mathematics/FiniteTypes.v#L418) · definition

```text
∏ {A : Type} (f : is_finite A) (a : A) (c : is_finite (punctured a)),
cardinal f = Nat.succ (cardinal c)
```

## Notation in context

[Line 2](../../../Mathematics/FiniteTypes.v#L2) · `Local Notation N := Nat.`

[Line 4](../../../Mathematics/FiniteTypes.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 363](../../../Mathematics/FiniteTypes.v#L363) · `Local Notation Q := (SetQuotient (λ x y ↦ HProp.carrier (R x y))).`

[Line 399](../../../Mathematics/FiniteTypes.v#L399) · `Local Notation C := (punctured a).`
