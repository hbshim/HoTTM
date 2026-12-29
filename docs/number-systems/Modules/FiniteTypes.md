# FiniteTypes

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v)

```text
Require Import HoTTM.Mathematics.FiniteTypes.
```

## Definitions and results

### Enumeration

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L7) · definition

```text
Type → Type
```

### is_finite

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L10) · definition

```text
Type → Type
```

### reindex_enumeration

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L15) · definition

```text
∏ {A B : Type}, A ≃ B → ∏ {n : N}, B ≃ Fin n → A ≃ Fin n
```

### finite_under_equiv

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L23) · definition

```text
∏ {A B : Type}, A ≃ B → is_finite A → is_finite B
```

### fin_value

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L27) · definition

```text
∏ {n : N}, Fin n → N
```

### fin_value_injective

[Line 29](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L29) · definition

```text
∏ (n : N) (i j : Fin n), fin_value i = fin_value j → i = j
```

### fin_decides_equality

[Line 41](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L41) · definition

```text
∏ n : N, equality_decision (Fin n)
```

### enumeration_decides_equality

[Line 44](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L44) · definition

```text
∏ {A : Type}, Enumeration A → equality_decision A
```

### finite_is_set

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L47) · definition

```text
∏ {A : Type}, is_finite A → is_set A
```

### finite_decides_equality

[Line 56](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L56) · definition

```text
∏ {A : Type}, is_finite A → equality_decision A
```

### exchange

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L62) · definition

```text
∏ {A : Type}, equality_decision A → A → A → A → A
```

### exchange_left

[Line 63](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L63) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b : A), exchange dec a b a = b
```

### exchange_right

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L64) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b : A), exchange dec a b b = a
```

### exchange_fixed

[Line 70](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L70) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b x : A),
unequal x a → unequal x b → exchange dec a b x = x
```

### exchange_twice

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L72) · definition

```text
∏ {A : Type} (dec : equality_decision A) (a b x : A),
exchange dec a b (exchange dec a b x) = x
```

### transposition

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L80) · definition

```text
∏ {A : Type}, equality_decision A → A → A → A ≃ A
```

### next_not_first

[Line 85](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L85) · definition

```text
∏ {n : N} (i : Fin n), unequal (Nat.next i) Nat.first
```

### tail_index

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L87) · definition

```text
∏ {n : N} (j : Fin (Nat.succ n)), unequal j Nat.first → Fin n
```

### next_tail

[Line 89](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L89) · definition

```text
∏ {n : N} (j : Fin (Nat.succ n)) (h : unequal j Nat.first),
Nat.next (tail_index j h) = j
```

### finite_injection_bound

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L94) · definition

```text
∏ (n m : N) (f : Fin n → Fin m), injective f → n ≤ m
```

### fin_cardinality_unique

[Line 111](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L111) · definition

```text
∏ {m n : N}, Fin m ≃ Fin n → m = n
```

### cardinal_description

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L115) · definition

```text
Type → Type
```

### cardinal_description_is_prop

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L117) · definition

```text
∏ A : Type, is_prop (cardinal_description A)
```

### finite_cardinal_description

[Line 124](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L124) · definition

```text
∏ {A : Type}, is_finite A → cardinal_description A
```

### cardinal

[Line 126](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L126) · definition

```text
∏ {A : Type}, is_finite A → N
```

### cardinal_of_enumeration

[Line 127](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L127) · definition

```text
∏ {A : Type} (f : is_finite A) (n : N), A ≃ Fin n → cardinal f = n
```

### cardinal_eq_of_equiv

[Line 130](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L130) · definition

```text
∏ {A B : Type} (f : is_finite A) (g : is_finite B), A ≃ B → cardinal f = cardinal g
```

### sum_map

[Line 134](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L134) · definition

```text
∏ {A B C D : Type}, (A → C) → (B → D) → (A + B)%type → (C + D)%type
```

### sum_equivalence

[Line 136](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L136) · definition

```text
∏ {A B C D : Type}, A ≃ C → B ≃ D → A + B ≃ C + D
```

### fin_sum

[Line 143](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L143) · definition

```text
∏ n m : N, Fin n + Fin m ≃ Fin (n + m)
```

### finite_tuple

[Line 169](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L169) · definition

```text
Type → N → Type
```

### tabulate

[Line 172](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L172) · definition

```text
∏ {A : Type} (n : N), (Fin n → A) → finite_tuple A n
```

### tuple_entry

[Line 178](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L178) · definition

```text
∏ {A : Type} (n : N), finite_tuple A n → Fin n → A
```

### entry_tabulate

[Line 184](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L184) · definition

```text
∏ {A : Type} (n : N) (f : Fin n → A) (i : Fin n),
tuple_entry n (tabulate n f) i = f i
```

### tabulate_entry

[Line 193](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L193) · definition

```text
∏ {A : Type} (n : N) (t : finite_tuple A n), tabulate n (tuple_entry n t) = t
```

### finite_tuple_equiv

[Line 200](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L200) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n ≃ (Fin n → A)
```

### finite_tuple_identity

[Line 204](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L204) · definition

```text
∏ (A : Type) (n : N), finite_tuple A n = (Fin n → A)
```

### update_entry

[Line 207](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L207) · definition

```text
∏ {A : Type} {n : N}, (Fin n → A) → Fin n → A → Fin n → A
```

### updated_entry

[Line 210](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L210) · definition

```text
∏ {A : Type} {n : N} (f : Fin n → A) (i : Fin n) (x : A), update_entry f i x i = x
```

### append_entries

[Line 218](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L218) · definition

```text
∏ {A : Type} {m n : N}, (Fin m → A) → (Fin n → A) → Fin (m + n) → A
```

### append_constant_entries

[Line 221](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L221) · definition

```text
∏ {A : Type} (m n : N) (x : A) (i : Fin (m + n)),
append_entries (λ _ : Fin m ↦ x) (λ _ : Fin n ↦ x) i = x
```

### sigma_fin_zero

[Line 225](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L225) · definition

```text
∏ P : Fin 0 → Type, (∑ i : Fin 0, P i) ≃ Fin 0
```

### sigma_fin_succ

[Line 229](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L229) · definition

```text
∏ {n : N} (P : Fin (Nat.succ n) → Type),
(∑ i : Fin (Nat.succ n), P i) ≃ P Nat.first + (∑ i : Fin n, P (Nat.next i))
```

### finite_sum

[Line 243](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L243) · definition

```text
∏ n : N, (Fin n → N) → N
```

### enumerate_sigma_fin

[Line 246](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L246) · definition

```text
∏ (n : N) (P : Fin n → Type) (w : ∏ i : Fin n, Enumeration (P i)),
(∑ i : Fin n, P i) ≃ Fin (finite_sum n (λ i : Fin n ↦ (w i).1))
```

### finite_choice_fin

[Line 257](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L257) · definition

```text
∏ (n : N) (P : Fin n → Type),
(∏ i : Fin n, PropTrunc (P i)) → PropTrunc (∏ i : Fin n, P i)
```

### finite_sigma

[Line 266](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L266) · definition

```text
∏ {A : Type},
is_finite A → ∏ P : A → Type, (∏ a : A, is_finite (P a)) → is_finite (∑ a : A, P a)
```

### search_fin

[Line 276](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L276) · definition

```text
∏ (n : N) (P : Fin n → Type),
(∏ i : Fin n, decidable (P i)) → decidable (∑ i : Fin n, P i)
```

### search_enumeration

[Line 287](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L287) · definition

```text
∏ {A : Type},
Enumeration A
→ ∏ P : A → Type, (∏ a : A, decidable (P a)) → decidable (∑ a : A, P a)
```

### prop_enumeration

[Line 293](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L293) · definition

```text
∏ P : HProp, decidable P → Enumeration P
```

### finite_subset

[Line 304](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L304) · definition

```text
∏ {A : Type},
is_finite A
→ ∏ P : A → HProp, (∏ a : A, decidable (P a)) → is_finite (∑ a : A, P a)
```

### repack_total

[Line 309](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L309) · definition

```text
∏ {A : Type} (P : A → Type), (∑ y, P y) ≃ (∑ y, P y)
```

### cardinal_sigma

[Line 317](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L317) · definition

```text
∏ {A : Type} {n : N} (e : Fin n ≃ A) (P : A → Type) (h : ∏ x : A, is_finite (P x))
(total : is_finite (∑ y, P y)),
cardinal total = finite_sum n (λ i : Fin n ↦ cardinal (h (e i)))
```

### sum_constant

[Line 329](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L329) · definition

```text
∏ n m : N, finite_sum n (λ _ : Fin n ↦ m) = n * m
```

### finite_product

[Line 331](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L331) · definition

```text
∏ {A B : Type}, is_finite A → is_finite B → is_finite (A × B)
```

### cardinal_product

[Line 334](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L334) · definition

```text
∏ {A B : Type} (f : is_finite A) (g : is_finite B),
cardinal (finite_product f g) = cardinal f * cardinal g
```

### select_preimage

[Line 342](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L342) · definition

```text
∏ {A B : Type},
Enumeration A
→ ∏ f : A → B, surjective f → equality_decision B → ∏ b : B, ∑ a : A, f a = b
```

### finite_surjective_image

[Line 350](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L350) · definition

```text
∏ {A B : Type} (f : A → B),
surjective f → is_finite A → equality_decision B → is_finite B
```

### quotient_decides_equality

[Line 368](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L368) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → equality_decision (SetQuotient (λ x y : A ↦ R x y))
```

### finite_quotient

[Line 371](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L371) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → is_finite A → is_finite (SetQuotient (λ x y : A ↦ R x y))
```

### quotient_representatives

[Line 373](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L373) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → Enumeration A → ∏ q : SetQuotient (λ x y : A ↦ R x y), ∑ a : A, quot a = q
```

### merely_quotient_representatives

[Line 375](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L375) · definition

```text
∏ {A : Type} (R : A → A → HProp),
EquivalenceRelation.relation_pred (λ x y : A ↦ R x y)
→ (∏ x y : A, decidable (R x y))
  → is_finite A
    → PropTrunc (∏ q : SetQuotient (λ x y : A ↦ R x y), ∑ a : A, quot a = q)
```

### fin_bound

[Line 379](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L379) · definition

```text
∏ {n : N} (i : Fin n), (n > fin_value i)%nat_compare
```

### bounded_index

[Line 382](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L382) · definition

```text
∏ n k : N, (n > k)%nat_compare → Fin n
```

### bounded_value

[Line 388](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L388) · definition

```text
∏ (n k : N) (h : (n > k)%nat_compare), fin_value (bounded_index n k h) = k
```

### bounded_naturals

[Line 394](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L394) · definition

```text
∏ n : N, Fin n ≃ (∑ k : N, (n > k)%nat_compare)
```

### punctured

[Line 400](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L400) · definition

```text
∏ {A : Type}, A → Type
```

### restore_point

[Line 404](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L404) · definition

```text
∏ {A : Type} (a : A), (1 + punctured a)%type → A
```

### split_point

[Line 405](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L405) · definition

```text
∏ {A : Type} (a x : A), decidable (x = a) → (1 + punctured a)%type
```

### restore_split

[Line 407](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L407) · definition

```text
∏ {A : Type} (a x : A) (d : decidable (x = a)),
restore_point a (split_point a x d) = x
```

### split_at_point

[Line 409](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L409) · definition

```text
∏ {A : Type} (a : A) (d : decidable (a = a)), Sum.inl One.pt = split_point a a d
```

### split_away

[Line 411](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L411) · definition

```text
∏ {A : Type} (a x : A) (h : unequal x a) (d : decidable (x = a)),
Sum.inr (x, h) = split_point a x d
```

### point_and_complement

[Line 415](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L415) · definition

```text
∏ {A : Type} (a : A), equality_decision A → 1 + punctured a ≃ A
```

### cardinal_punctured

[Line 422](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L422) · definition

```text
∏ {A : Type} (f : is_finite A) (a : A) (c : is_finite (punctured a)),
cardinal f = Nat.succ (cardinal c)
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 367](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L367) · `Local Notation Q := (SetQuotient (λ x y ↦ HProp.carrier (R x y))).`

[Line 403](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/FiniteTypes.v#L403) · `Local Notation C := (punctured a).`
