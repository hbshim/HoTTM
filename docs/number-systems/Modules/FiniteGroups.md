# FiniteGroups

[Prime factors and finite fields](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Applications.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v)

```text
Require Import HoTTM.Mathematics.Algebra.FiniteGroups.
```

## Definitions and results

### group_is_finite

[Line 6](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L6) · definition

```text
Group → Type
```

### coset_relation

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L13) · definition

```text
∏ {G : Group}, Subgroup G → G → G → HProp
```

### coset_laws

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L19) · definition

```text
∏ {G : Group} (H : Subgroup G),
EquivalenceRelation.relation_pred (λ x y : G ↦ coset_relation H x y)
```

### Cosets

[Line 32](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L32) · definition

```text
∏ {G : Group}, Subgroup G → Type
```

### coset

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L33) · definition

```text
∏ {G : Group} (H : Subgroup G), G → Cosets H
```

### coset_fiber

[Line 34](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L34) · definition

```text
∏ {G : Group} (H : Subgroup G), Cosets H → Type
```

### coset_at

[Line 35](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L35) · definition

```text
∏ {G : Group} (H : Subgroup G) (x : G),
subgroup_carrier H ≃ coset_fiber H (coset H x)
```

### cosets_equivalent

[Line 45](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L45) · definition

```text
∏ {G : Group} (H : Subgroup G) (q : Cosets H),
PropTrunc (subgroup_carrier H ≃ coset_fiber H q)
```

### coset_decision

[Line 47](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L47) · definition

```text
∏ {G : Group} (H : Subgroup G),
(∏ x : G, decidable (Subgroup.member H x))
→ ∏ x y : G, decidable (coset_relation H x y)
```

### coset_equivalence_from_representative

[Line 55](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L55) · definition

```text
∏ {G : Group} (H : Subgroup G) (q : Cosets H),
(∑ a : G, coset H a = q) → subgroup_carrier H ≃ coset_fiber H q
```

### enumerated_coset_equivalence

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L57) · definition

```text
∏ {G : Group} (H : Subgroup G),
Enumeration G
→ (∏ x : G, decidable (Subgroup.member H x))
  → ∏ q : Cosets H, subgroup_carrier H ≃ coset_fiber H q
```

### coset_decomposition

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L60) · definition

```text
∏ {G : Group} (H : Subgroup G),
(∏ q : Cosets H, ∑ x : G, coset H x = q) → Cosets H × subgroup_carrier H ≃ G
```

### subgroup_decidable

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L72) · definition

```text
∏ {G : Group} (H : Subgroup G),
group_is_finite G
→ is_finite (subgroup_carrier H) → ∏ x : G, decidable (Subgroup.member H x)
```

### finite_cosets

[Line 81](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L81) · definition

```text
∏ {G : Group} (H : Subgroup G),
group_is_finite G
→ is_finite (subgroup_carrier H)
  → is_finite (SetQuotient (λ x y : G ↦ coset_relation H x y))
```

### lagrange

[Line 84](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L84) · definition

```text
∏ {G : Group} (H : Subgroup G) (g : group_is_finite G)
(h : is_finite (subgroup_carrier H)),
cardinal g = cardinal (finite_cosets H g h) * cardinal h
```

### lagrange_divides

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L92) · definition

```text
∏ {G : Group} (H : Subgroup G) (g : group_is_finite G)
(h : is_finite (subgroup_carrier H)), natural_divides (cardinal h) (cardinal g)
```

### lagrange_decidable_subgroup

[Line 96](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L96) · definition

```text
∏ {G : Group} (H : Subgroup G) (g : group_is_finite G)
(d : ∏ x : G, decidable (Subgroup.member H x)),
let h := finite_subset g (Subgroup.member H) d in
cardinal g = cardinal (finite_cosets H g h) * cardinal h
```

### returns

[Line 106](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L106) · definition

```text
∏ G : Group, G → N → Type
```

### power_gap

[Line 107](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L107) · definition

```text
∏ (G : Group) (x : G) {a b : N} (h : (b > a)%nat_compare),
group_power G x a = group_power G x b → returns G x h.1
```

### distinct_powers

[Line 111](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L111) · definition

```text
∏ (G : Group) (x : G) (n : N),
(∏ d : N, (n > d)%nat_compare → returns G x d → 0)
→ injective (group_power G x ∘ fin_value)
```

### least_return

[Line 124](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L124) · definition

```text
∏ (G : Group) (x : G), group_is_finite G → ∑ k : N, first_witness (returns G x) k
```

### element_order

[Line 133](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L133) · definition

```text
∏ G : Group, G → group_is_finite G → N
```

### power_order

[Line 134](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L134) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G),
group_power G x (element_order G x g) = Group.identity G
```

### power_remainder

[Line 135](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L135) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G) (n : N),
∑ r : N,
(element_order G x g > r)%nat_compare × (group_power G x n = group_power G x r)
```

### element_order_divides_iff

[Line 145](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L145) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G) (n : N),
natural_divides (element_order G x g) n ↔ group_power G x n = Group.identity G
```

### inverse_power

[Line 168](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L168) · definition

```text
∏ (G : Group) (x : G),
group_is_finite G
→ ∏ n : N, ∑ d : N, group_power G x d = Group.inverse G (group_power G x n)
```

### word_exponent

[Line 175](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L175) · definition

```text
∏ (G : Group) (x : G),
group_is_finite G → ∏ {z : G}, GeneratedBy x z → ∑ n : N, group_power G x n = z
```

### cyclic_index

[Line 183](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L183) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G)
(z : subgroup_carrier (cyclic_subgroup x)),
∑ i : Fin (element_order G x g), group_power G x (fin_value i) = z.1
```

### enumerate_cyclic

[Line 192](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L192) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G),
Fin (element_order G x g) ≃ subgroup_carrier (cyclic_subgroup x)
```

### cyclic_finite

[Line 200](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L200) · definition

```text
∏ (G : Group) (x : G),
group_is_finite G → is_finite (subgroup_carrier (cyclic_subgroup x))
```

### order_is_cyclic_cardinal

[Line 201](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L201) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G),
element_order G x g = cardinal (cyclic_finite G x g)
```

### finite_group_power

[Line 202](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L202) · definition

```text
∏ (G : Group) (x : G) (g : group_is_finite G),
group_power G x (cardinal g) = Group.identity G
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L10) · `Local Notation Hs := (subgroup_carrier H).`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L11) · `Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.`

[Line 104](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L104) · `Local Notation power := (group_power G x).`

[Line 105](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L105) · `Local Notation e := (Group.identity G).`

[Line 165](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/FiniteGroups.v#L165) · `Local Notation power := (group_power G x).`
